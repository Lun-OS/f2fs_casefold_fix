// SPDX-License-Identifier: GPL-2.0
/*
 * KernelPatch module, arm64, Linux 5.10-6.12.
 * Keeps Default_Ignorable_Code_Point characters in NFDICF through the exported
 * utf8_* helpers, and adds a hash-less name fallback for casefolded f2fs
 * directories.  Requires KernelPatch BTF API and CONFIG_UNICODE=y.
 */

#include <compiler.h>
#include <kpmodule.h>
#include <hook.h>
#include <kbtf.h>
#include <kallsyms.h>
#include <common.h>
#include <log.h>
#include <linux/printk.h>
#include <linux/string.h>
#include <linux/errno.h>

KPM_NAME("f2fs-casefold-linear-fix");
KPM_VERSION("0.0.1");
KPM_LICENSE("GPL v2");
KPM_AUTHOR("Lun.");
KPM_DESCRIPTION("Unicode ignorable-code-point casefold fix + linear-search fallback for casefolded f2fs dentries");

#define F2FS_NAME_LEN 255
#define F2FS_SLOT_LEN 8
#define F2FS_SLOT_LEN_BITS 3
#define SIZE_OF_DIR_ENTRY 11
#define MAX_DIR_HASH_DEPTH 63
#define MAX_DIR_BUCKETS (1U << ((MAX_DIR_HASH_DEPTH / 2) - 1))
#define MAX_FALLBACK_BUCKETS 65536

#define F2FS_FILENAME_USR_OFF 0
#define F2FS_FILENAME_HASH_OFF 24

#define KP_S_ENCRYPTED (1 << 14)
#define KP_S_CASEFOLD (1 << 15)
#define KP_SB_ENC_STRICT_MODE_FL (1 << 0)

/* On-stack folded name buffer; f2fs names are <= F2FS_NAME_LEN bytes. */
#define KP_FOLD_BUF 512
/* Let the original function handle the input. */
#define KP_FALLBACK (-2)

struct kp_qstr {
    u32 hash;
    u32 len;
    const u8 *name;
};

struct kp_dir_entry {
    u32 hash_code;
    u32 ino;
    u16 name_len;
    u8 file_type;
} __packed;

struct kp_dentry_ptr {
    void *inode;
    void *bitmap;
    struct kp_dir_entry *dentry;
    u8 (*filename)[F2FS_SLOT_LEN];
    int max;
    int nr_bitmap;
};

_Static_assert(sizeof(struct kp_qstr) == 16, "qstr layout");
_Static_assert(__builtin_offsetof(struct kp_qstr, name) == 8, "qstr layout");
_Static_assert(sizeof(struct kp_dir_entry) == SIZE_OF_DIR_ENTRY, "f2fs_dir_entry layout");

/*
 * Default_Ignorable_Code_Point ranges, Unicode 12.1.0.
 * Every code point has ccc=0, no case mapping and no canonical decomposition,
 * so the fixed tables fold it to itself.
 */
struct kp_range {
    u32 first;
    u32 last;
};

static const struct kp_range kp_dicp_ranges[] = {
    { 0x00AD, 0x00AD },     { 0x034F, 0x034F },     { 0x061C, 0x061C },
    { 0x115F, 0x1160 },     { 0x17B4, 0x17B5 },     { 0x180B, 0x180E },
    { 0x200B, 0x200F },     { 0x202A, 0x202E },     { 0x2060, 0x206F },
    { 0x3164, 0x3164 },     { 0xFE00, 0xFE0F },     { 0xFEFF, 0xFEFF },
    { 0xFFA0, 0xFFA0 },     { 0xFFF0, 0xFFF8 },     { 0x1BCA0, 0x1BCA3 },
    { 0x1D173, 0x1D17A },   { 0xE0000, 0xE0FFF },
};

static int kp_is_dicp(u32 cp)
{
    int lo = 0, hi = (int)(sizeof(kp_dicp_ranges) / sizeof(kp_dicp_ranges[0])) - 1;

    if (cp < kp_dicp_ranges[0].first)
        return 0;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (cp < kp_dicp_ranges[mid].first)
            hi = mid - 1;
        else if (cp > kp_dicp_ranges[mid].last)
            lo = mid + 1;
        else
            return 1;
    }
    return 0;
}

/* Returns the sequence length, or 0 on an invalid sequence. */
static int kp_utf8_decode(const u8 *p, size_t len, u32 *cp)
{
    u8 c = p[0];
    u32 v;
    int n, i;

    if (c < 0x80) {
        *cp = c;
        return 1;
    }
    if ((c & 0xE0) == 0xC0) {
        v = c & 0x1F;
        n = 2;
    } else if ((c & 0xF0) == 0xE0) {
        v = c & 0x0F;
        n = 3;
    } else if ((c & 0xF8) == 0xF0) {
        v = c & 0x07;
        n = 4;
    } else {
        return 0;
    }
    if ((size_t)n > len)
        return 0;
    for (i = 1; i < n; i++) {
        if ((p[i] & 0xC0) != 0x80)
            return 0;
        v = (v << 6) | (p[i] & 0x3F);
    }
    if (n == 2 && v < 0x80)
        return 0;
    if (n == 3 && (v < 0x800 || (v >= 0xD800 && v <= 0xDFFF)))
        return 0;
    if (n == 4 && (v < 0x10000 || v > 0x10FFFF))
        return 0;
    *cp = v;
    return n;
}

static int kp_utf8_encode(u32 cp, u8 *out)
{
    if (cp < 0x80) {
        out[0] = (u8)cp;
        return 1;
    }
    if (cp < 0x800) {
        out[0] = (u8)(0xC0 | (cp >> 6));
        out[1] = (u8)(0x80 | (cp & 0x3F));
        return 2;
    }
    if (cp < 0x10000) {
        out[0] = (u8)(0xE0 | (cp >> 12));
        out[1] = (u8)(0x80 | ((cp >> 6) & 0x3F));
        out[2] = (u8)(0x80 | (cp & 0x3F));
        return 3;
    }
    out[0] = (u8)(0xF0 | (cp >> 18));
    out[1] = (u8)(0x80 | ((cp >> 12) & 0x3F));
    out[2] = (u8)(0x80 | ((cp >> 6) & 0x3F));
    out[3] = (u8)(0x80 | (cp & 0x3F));
    return 4;
}

/* 1: contains DICP, 0: none, -1: undecodable. */
static int kp_str_has_dicp(const struct kp_qstr *s)
{
    size_t i = 0;
    int found = 0;

    while (i < s->len) {
        u32 cp;
        int n = kp_utf8_decode(s->name + i, s->len - i, &cp);

        if (n <= 0)
            return -1;
        if (kp_is_dicp(cp))
            found = 1;
        i += (size_t)n;
    }
    return found;
}

/* Resolved at init; never linked directly against the kernel. */
static int (*kf_utf8_casefold)(const void *um, const struct kp_qstr *str, u8 *dest, size_t dlen);
static int (*kf_utf8_strncasecmp_folded)(const void *um, const struct kp_qstr *folded,
                                         const struct kp_qstr *str);
static int (*kf_generic_ci_match)(const void *parent, const struct kp_qstr *name,
                                  const struct kp_qstr *folded_name, const u8 *de_name, u32 de_name_len);
static unsigned long (*kf_module_lookup)(const char *name);

/* Originals returned by hook() backup trampolines. */
static int (*orig_utf8_casefold)(const void *um, const struct kp_qstr *str, u8 *dest, size_t dlen);
static int (*orig_utf8_strncasecmp_folded)(const void *um, const struct kp_qstr *cf,
                                           const struct kp_qstr *s1);
static int (*orig_utf8_strncasecmp)(const void *um, const struct kp_qstr *s1, const struct kp_qstr *s2);
static int (*orig_utf8_casefold_hash)(const void *um, const void *salt, struct kp_qstr *str);
static struct kp_dir_entry *(*orig_find_target)(const void *d, const void *fname, int *max_slots);
static struct kp_dir_entry *(*orig_find_entry)(void *dir, const void *fname, void **res_page);

/* BTF offsets resolved at init. */
static long off_inode_i_sb = -1;
static long off_inode_i_size = -1;
static long off_inode_i_flags = -1;
static long off_sb_s_encoding = -1;
static long off_sb_s_encoding_flags = -1;
static long off_sb_s_blocksize = -1;
static long off_fname_usr = F2FS_FILENAME_USR_OFF;
static long off_fname_hash = F2FS_FILENAME_HASH_OFF;

#define CF_LAYOUT_RECOMPUTE 0
#define CF_LAYOUT_FSCRYPT_STR 1
#define CF_LAYOUT_QSTR 2
static long off_fname_cf = -1;
static int cf_layout = CF_LAYOUT_RECOMPUTE;

static long off_ii_vfs_inode = 0;
static long off_ii_i_dir_level = -1;
static long off_ii_i_current_depth = -1;

static void *hooked_find_entry;
static void *hooked_find_target;
static void *hooked_utf8_casefold;
static void *hooked_utf8_strncasecmp_folded;
static void *hooked_utf8_strncasecmp;
static void *hooked_utf8_casefold_hash;

/* 0: unknown, 1: old tables, 2: fixed tables. */
static int unicode_mode;

static inline void *kp_err_ptr(long err)
{
    return (void *)(unsigned long)err;
}

extern unsigned long kallsyms_lookup_name_by_suffix(const char *name);

static void *kp_find_symbol(const char *name)
{
    unsigned long addr = kallsyms_lookup_name(name);

    if (!addr && kf_module_lookup)
        addr = kf_module_lookup(name);
    if (!addr)
        addr = kallsyms_lookup_name_by_suffix(name);
    return (void *)addr;
}

static int kp_streq(const char *a, const char *b)
{
    if (!a || !b)
        return 0;
    while (*a && *a == *b) {
        a++;
        b++;
    }
    return *a == *b;
}

/*
 * Probe "a<U+200B>b" with the kernel's own utf8_casefold:
 * old tables return 2 bytes, fixed tables return 5.
 */
static void kp_detect_unicode_mode(const void *um)
{
    static const u8 probe[] = { 'a', 0xE2, 0x80, 0x8B, 'b' };
    struct kp_qstr q = { 0, sizeof(probe), probe };
    u8 out[16];
    int r, mode;

    if (unicode_mode)
        return;
    if (!orig_utf8_casefold || !um) {
        unicode_mode = 1;
        return;
    }
    r = orig_utf8_casefold(um, &q, out, sizeof(out));
    if (r == 5 && out[1] == 0xE2 && out[2] == 0x80 && out[3] == 0x8B)
        mode = 2;
    else
        mode = 1;
    unicode_mode = mode;
    pr_info("f2fs-casefold-fix: kernel utf8 tables %s\n",
            mode == 2 ? "already fixed (unicode hooks pass-through)"
                      : "old (emulating fixed NFDICF)");
}

/*
 * Fold with the fixed NFDICF semantics: non-DICP runs go through the original
 * utf8_casefold(), DICP code points are emitted unchanged.
 * Returns the folded length, -EINVAL on invalid input or short dest, or
 * KP_FALLBACK when the original should handle the whole string.
 */
static int kp_casefold_ex(const void *um, const struct kp_qstr *str, u8 *dest, size_t dlen)
{
    const u8 *s = str->name;
    size_t slen = str->len;
    size_t i = 0, out = 0;

    while (i < slen) {
        size_t seg_start = i;
        u32 cp = 0;
        int n = 0;

        while (i < slen) {
            n = kp_utf8_decode(s + i, slen - i, &cp);
            if (n <= 0)
                return KP_FALLBACK;
            if (kp_is_dicp(cp))
                break;
            i += (size_t)n;
        }

        if (i > seg_start) {
            struct kp_qstr seg;
            int r;

            seg.hash = 0;
            seg.len = (u32)(i - seg_start);
            seg.name = s + seg_start;
            if (out >= dlen)
                return -EINVAL;
            r = orig_utf8_casefold(um, &seg, dest + out, dlen - out);
            if (r < 0)
                return r;
            out += (size_t)r;
        }

        if (i < slen) {
            u8 tmp[4];
            int en = kp_utf8_encode(cp, tmp);

            if (out + (size_t)en >= dlen)
                return -EINVAL;
            memcpy(dest + out, tmp, (size_t)en);
            out += (size_t)en;
            i += (size_t)n;
        }
    }

    if (out >= dlen)
        return -EINVAL;
    dest[out] = 0;
    return (int)out;
}

static int replace_utf8_casefold(const void *um, const struct kp_qstr *str, u8 *dest, size_t dlen)
{
    int has, r;

    if (!str || !str->name)
        return orig_utf8_casefold(um, str, dest, dlen);
    kp_detect_unicode_mode(um);
    if (unicode_mode == 2)
        return orig_utf8_casefold(um, str, dest, dlen);
    has = kp_str_has_dicp(str);
    if (has <= 0)
        return orig_utf8_casefold(um, str, dest, dlen);
    r = kp_casefold_ex(um, str, dest, dlen);
    if (r == KP_FALLBACK)
        return orig_utf8_casefold(um, str, dest, dlen);
    return r;
}

static int replace_utf8_strncasecmp_folded(const void *um, const struct kp_qstr *cf,
                                           const struct kp_qstr *s1)
{
    u8 buf[KP_FOLD_BUF];
    int has, r;

    if (!cf || !cf->name || !s1 || !s1->name)
        return orig_utf8_strncasecmp_folded(um, cf, s1);
    kp_detect_unicode_mode(um);
    if (unicode_mode == 2)
        return orig_utf8_strncasecmp_folded(um, cf, s1);
    if (cf->len >= sizeof(buf))
        return orig_utf8_strncasecmp_folded(um, cf, s1);
    has = kp_str_has_dicp(s1);
    if (has <= 0)
        return orig_utf8_strncasecmp_folded(um, cf, s1);
    r = kp_casefold_ex(um, s1, buf, sizeof(buf));
    if (r == KP_FALLBACK || r == -EINVAL)
        return orig_utf8_strncasecmp_folded(um, cf, s1);
    if ((u32)r != cf->len)
        return 1;
    return memcmp(buf, cf->name, (size_t)r) ? 1 : 0;
}

static int replace_utf8_strncasecmp(const void *um, const struct kp_qstr *s1,
                                    const struct kp_qstr *s2)
{
    u8 b1[KP_FOLD_BUF], b2[KP_FOLD_BUF];
    int h1, h2, r1, r2;

    if (!s1 || !s1->name || !s2 || !s2->name)
        return orig_utf8_strncasecmp(um, s1, s2);
    kp_detect_unicode_mode(um);
    if (unicode_mode == 2)
        return orig_utf8_strncasecmp(um, s1, s2);
    h1 = kp_str_has_dicp(s1);
    h2 = kp_str_has_dicp(s2);
    if (h1 <= 0 && h2 <= 0)
        return orig_utf8_strncasecmp(um, s1, s2);
    r1 = kp_casefold_ex(um, s1, b1, sizeof(b1));
    r2 = kp_casefold_ex(um, s2, b2, sizeof(b2));
    if (r1 == KP_FALLBACK || r2 == KP_FALLBACK || r1 == -EINVAL || r2 == -EINVAL)
        return orig_utf8_strncasecmp(um, s1, s2);
    if (r1 != r2)
        return 1;
    return memcmp(b1, b2, (size_t)r1) ? 1 : 0;
}

static int replace_utf8_casefold_hash(const void *um, const void *salt, struct kp_qstr *str)
{
    u8 buf[KP_FOLD_BUF];
    unsigned long h, c;
    int has, r, i;

    if (!str || !str->name)
        return orig_utf8_casefold_hash(um, salt, str);
    kp_detect_unicode_mode(um);
    if (unicode_mode == 2)
        return orig_utf8_casefold_hash(um, salt, str);
    has = kp_str_has_dicp(str);
    if (has <= 0)
        return orig_utf8_casefold_hash(um, salt, str);
    r = kp_casefold_ex(um, str, buf, sizeof(buf));
    if (r == KP_FALLBACK || r == -EINVAL)
        return orig_utf8_casefold_hash(um, salt, str);

    /* init_name_hash/partial_name_hash/end_name_hash, hash_long(x, 32). */
    h = (unsigned long)salt;
    for (i = 0; i < r; i++) {
        c = buf[i];
        h = (h + (c << 4) + (c >> 4)) * 11UL;
    }
    str->hash = (u32)((h * 0x61C8864680B583EBULL) >> 32);
    return 0;
}

struct match_ctx {
    void *dir;
    const struct kp_qstr *usr;
    const u8 *cf;
    int cf_len;
    void *um;
    int strict;
    int encrypted;
    u8 cf_buf[F2FS_NAME_LEN];
};

/* 1: match, 0: no match, negative errno. */
static int match_name(struct match_ctx *ctx, const u8 *de_name, u32 de_len)
{
    const struct kp_qstr *usr = ctx->usr;

    if (usr->len == de_len && !memcmp(usr->name, de_name, de_len))
        return 1;

    /* cf_len 0: unfolded query name, exact match only. */
    if (ctx->cf_len <= 0)
        return 0;

    if (kf_generic_ci_match) {
        struct kp_qstr cfq = { 0, (u32)ctx->cf_len, ctx->cf };
        return kf_generic_ci_match(ctx->dir, usr, &cfq, de_name, de_len);
    }

    if (ctx->encrypted)
        return 0;

    if (kf_utf8_strncasecmp_folded) {
        struct kp_qstr cfq = { 0, (u32)ctx->cf_len, ctx->cf };
        struct kp_qstr deq = { 0, de_len, de_name };
        int res = kf_utf8_strncasecmp_folded(ctx->um, &cfq, &deq);
        if (res < 0 && !ctx->strict)
            res = (cfq.len == deq.len && !memcmp(cfq.name, deq.name, cfq.len)) ? 0 : -1;
        return res == 0 ? 1 : 0;
    }

    return 0;
}

/* Returns 0 when the directory cannot be matched against, negative otherwise. */
static int prepare_ctx(void *dir, const void *fname, const struct kp_qstr *usr, struct match_ctx *ctx)
{
    void *sb = *(void **)((u8 *)dir + off_inode_i_sb);
    void *um;
    u32 iflags;

    if (!sb)
        return -1;
    um = *(void **)((u8 *)sb + off_sb_s_encoding);
    if (!um)
        return -1;

    memset(ctx, 0, sizeof(*ctx));
    ctx->dir = dir;
    ctx->usr = usr;
    ctx->um = um;

    /* f2fs_filename.cf_name is NULL when f2fs left the name unfolded. */
    if (cf_layout == CF_LAYOUT_QSTR && off_fname_cf >= 0) {
        u32 len = *(u32 *)((const u8 *)fname + off_fname_cf + 4);
        const u8 *name = *(const u8 *const *)((const u8 *)fname + off_fname_cf + 8);
        if (name && len > 0 && len <= F2FS_NAME_LEN) {
            ctx->cf = name;
            ctx->cf_len = (int)len;
        }
    } else if (cf_layout == CF_LAYOUT_FSCRYPT_STR && off_fname_cf >= 0) {
        const u8 *name = *(const u8 *const *)((const u8 *)fname + off_fname_cf);
        u32 len = *(u32 *)((const u8 *)fname + off_fname_cf + 8);
        if (name && len > 0 && len <= F2FS_NAME_LEN) {
            ctx->cf = name;
            ctx->cf_len = (int)len;
        }
    } else {
        ctx->cf = ctx->cf_buf;
        ctx->cf_len = kf_utf8_casefold(um, usr, ctx->cf_buf, F2FS_NAME_LEN);
        if (ctx->cf_len <= 0)
            ctx->cf_len = 0;
    }

    if (off_sb_s_encoding_flags >= 0)
        ctx->strict = (*(u16 *)((u8 *)sb + off_sb_s_encoding_flags) & KP_SB_ENC_STRICT_MODE_FL) ? 1 : 0;
    iflags = *(u32 *)((u8 *)dir + off_inode_i_flags);
    ctx->encrypted = (iflags & KP_S_ENCRYPTED) ? 1 : 0;
    return 0;
}

/* Hash-less f2fs_find_target_dentry; keeps the max_slots semantics. */
static struct kp_dir_entry *scan_dentry_ptr(const struct kp_dentry_ptr *d, struct match_ctx *ctx,
                                            int *max_slots)
{
    const u8 *bitmap = (const u8 *)d->bitmap;
    unsigned long bit_pos = 0;
    unsigned int max = (unsigned int)d->max;
    int max_len = 0;
    struct kp_dir_entry *de;

    if (max_slots)
        *max_slots = 0;
    while (bit_pos < max) {
        u32 nlen;
        int res;

        if (!((bitmap[bit_pos >> 3] >> (bit_pos & 7)) & 1)) {
            bit_pos++;
            max_len++;
            continue;
        }

        de = &d->dentry[bit_pos];
        nlen = de->name_len;
        if (!nlen) {
            bit_pos++;
            continue;
        }
        if (nlen > F2FS_NAME_LEN)
            break;

        res = match_name(ctx, d->filename[bit_pos], nlen);
        if (res < 0)
            return (struct kp_dir_entry *)kp_err_ptr(res);
        if (res > 0)
            goto found;

        if (max_slots && max_len > *max_slots)
            *max_slots = max_len;
        max_len = 0;

        bit_pos += (nlen + F2FS_SLOT_LEN - 1) >> F2FS_SLOT_LEN_BITS;
    }

    de = NULL;
found:
    if (max_slots && max_len > *max_slots)
        *max_slots = max_len;
    return de;
}

/* Replacement for f2fs_find_target_dentry(d, fname, max_slots). */
static struct kp_dir_entry *replace_find_target(const struct kp_dentry_ptr *d, const void *fname,
                                                int *max_slots)
{
    const struct kp_qstr *usr;
    struct match_ctx ctx;
    u32 iflags;

    if (!d || !d->inode || !d->bitmap || !d->dentry || !d->filename || !fname)
        return orig_find_target(d, fname, max_slots);
    if (d->max <= 0 || d->max > 8192)
        return orig_find_target(d, fname, max_slots);

    iflags = *(u32 *)((u8 *)d->inode + off_inode_i_flags);
    if (!(iflags & KP_S_CASEFOLD))
        return orig_find_target(d, fname, max_slots);
    if ((iflags & KP_S_ENCRYPTED) && !kf_generic_ci_match)
        return orig_find_target(d, fname, max_slots);

    usr = *(const struct kp_qstr *const *)((const u8 *)fname + off_fname_usr);
    if (!usr || !usr->name || usr->len == 0 || usr->len > F2FS_NAME_LEN)
        return orig_find_target(d, fname, max_slots);
    if (prepare_ctx(d->inode, fname, usr, &ctx) < 0)
        return orig_find_target(d, fname, max_slots);

    return scan_dentry_ptr(d, &ctx, max_slots);
}

static u32 kp_dir_buckets(unsigned int level, int dir_level)
{
    if (level + (unsigned int)dir_level < MAX_DIR_HASH_DEPTH / 2)
        return 1U << (level + (unsigned int)dir_level);
    return MAX_DIR_BUCKETS;
}

/*
 * Replacement for __f2fs_find_entry(dir, fname, res_page).
 * find_in_level()/find_in_block() are inlined into the original and absent
 * from kallsyms, so after a miss in a casefolded block directory the original
 * is re-entered with fname->hash set to each bucket index.  The backup
 * trampoline keeps this from recursing.
 */
static struct kp_dir_entry *replace_find_entry(void *dir, const void *fname, void **res_page)
{
    struct kp_dir_entry *de;
    const struct kp_qstr *usr;
    void *sb;
    u8 *fi;
    u64 blocksize, isize;
    u32 iflags, saved_hash, nbuckets, k;
    int dir_level, max_depth;

    de = orig_find_entry(dir, fname, res_page);
    if (de || !res_page || *res_page || !dir || !fname)
        return de;

    iflags = *(u32 *)((u8 *)dir + off_inode_i_flags);
    if (!(iflags & KP_S_CASEFOLD))
        return de;
    if ((iflags & KP_S_ENCRYPTED) && !kf_generic_ci_match)
        return de;

    usr = *(const struct kp_qstr *const *)((const u8 *)fname + off_fname_usr);
    if (!usr || !usr->name || usr->len == 0 || usr->len > F2FS_NAME_LEN)
        return de;

    sb = *(void **)((u8 *)dir + off_inode_i_sb);
    if (!sb)
        return de;

    /* i_size < blocksize: inline directory, already scanned above. */
    blocksize = *(u64 *)((u8 *)sb + off_sb_s_blocksize);
    isize = *(u64 *)((u8 *)dir + off_inode_i_size);
    if (blocksize >= 4096 && isize < blocksize)
        return de;

    fi = (u8 *)dir - off_ii_vfs_inode;
    dir_level = (int)*(u8 *)(fi + off_ii_i_dir_level);
    max_depth = (int)*(u32 *)(fi + off_ii_i_current_depth);
    if (max_depth <= 0)
        return de;
    if (max_depth > MAX_DIR_HASH_DEPTH)
        max_depth = MAX_DIR_HASH_DEPTH;

    /* nbucket(level) is a power of two (or MAX_DIR_BUCKETS), so hashes
     * 0..nbuckets-1 hit every bucket of every level. */
    nbuckets = kp_dir_buckets((unsigned int)(max_depth - 1), dir_level);
    if (nbuckets > MAX_FALLBACK_BUCKETS)
        nbuckets = MAX_FALLBACK_BUCKETS;

    saved_hash = *(u32 *)((const u8 *)fname + off_fname_hash);
    for (k = 0; k < nbuckets; k++) {
        *(u32 *)((u8 *)fname + off_fname_hash) = k;
        de = orig_find_entry(dir, fname, res_page);
        if (de || *res_page)
            break;
    }
    *(u32 *)((u8 *)fname + off_fname_hash) = saved_hash;

    return de;
}

static long f2fs_casefold_fix_init(const char *args, const char *event, void *reserved)
{
    long r, r2;
    long inode_size;

    (void)args;
    (void)event;
    (void)reserved;

    pr_info("f2fs-casefold-fix: init, kernel=0x%x\n", kver);

    if (!kp_btf_available()) {
        pr_err("f2fs-casefold-fix: kernel BTF unavailable, abort\n");
        return -1;
    }

    off_inode_i_sb = kp_btf_member_offset("inode", "i_sb");
    off_inode_i_size = kp_btf_member_offset("inode", "i_size");
    off_inode_i_flags = kp_btf_member_offset("inode", "i_flags");
    off_sb_s_encoding = kp_btf_member_offset("super_block", "s_encoding");
    off_sb_s_encoding_flags = kp_btf_member_offset("super_block", "s_encoding_flags");
    off_sb_s_blocksize = kp_btf_member_offset("super_block", "s_blocksize");

    r = kp_btf_member_offset("f2fs_filename", "usr_fname");
    if (r >= 0)
        off_fname_usr = r;
    r = kp_btf_member_offset("f2fs_filename", "hash");
    if (r >= 0)
        off_fname_hash = r;

    /* f2fs_filename.cf_name: fscrypt_str before 6.12, qstr from 6.12. */
    r = kp_btf_find_type("f2fs_filename");
    if (r > 0) {
        const char *mname;
        int mtid, kind, n, i;
        long bitoff, sz;

        n = kp_btf_type_info((int)r, NULL, &kind, &sz);
        for (i = 0; i < n; i++) {
            if (kp_btf_member((int)r, i, &mname, &mtid, &bitoff) != 0 || !mname)
                continue;
            if (!kp_streq(mname, "cf_name"))
                continue;
            off_fname_cf = bitoff >> 3;
            mtid = kp_btf_skip_mod(mtid);
            if (mtid > 0) {
                const char *tname = NULL;
                int tk;
                long tsz;

                kp_btf_type_info(mtid, &tname, &tk, &tsz);
                if (kp_streq(tname, "qstr"))
                    cf_layout = CF_LAYOUT_QSTR;
                else if (kp_streq(tname, "fscrypt_str"))
                    cf_layout = CF_LAYOUT_FSCRYPT_STR;
            }
            break;
        }
    }

    r = kp_btf_member_offset("f2fs_inode_info", "vfs_inode");
    if (r >= 0)
        off_ii_vfs_inode = r;
    r = kp_btf_member_offset("f2fs_inode_info", "i_dir_level");
    r2 = kp_btf_member_offset("f2fs_inode_info", "i_current_depth");
    if (r < 0 || r2 < 0) {
        /* f2fs.ko: types absent from vmlinux BTF; vfs_inode + i_flags(8) +
         * i_advise(1) + i_dir_level(1) + i_current_depth(4). */
        inode_size = kp_btf_type_size("inode");
        if (inode_size <= 0) {
            pr_err("f2fs-casefold-fix: inode BTF size missing\n");
            return -1;
        }
        if (r < 0)
            r = inode_size + 9;
        if (r2 < 0)
            r2 = inode_size + 12;
        pr_info("f2fs-casefold-fix: f2fs_inode_info not in BTF, derived offsets %ld/%ld\n", r, r2);
    }
    off_ii_i_dir_level = r;
    off_ii_i_current_depth = r2;

    pr_info("f2fs-casefold-fix: offsets i_sb=%ld i_size=%ld i_flags=%ld s_encoding=%ld "
            "s_enc_flags=%ld s_blocksize=%ld fname_usr=%ld fname_hash=%ld fname_cf=%ld "
            "cf_layout=%d vfs_inode=%ld dir_level=%ld cur_depth=%ld\n",
            off_inode_i_sb, off_inode_i_size, off_inode_i_flags, off_sb_s_encoding,
            off_sb_s_encoding_flags, off_sb_s_blocksize, off_fname_usr, off_fname_hash,
            off_fname_cf, cf_layout, off_ii_vfs_inode, off_ii_i_dir_level,
            off_ii_i_current_depth);

    if (off_inode_i_sb < 0 || off_inode_i_size < 0 || off_inode_i_flags < 0 ||
        off_sb_s_encoding < 0 || off_sb_s_blocksize < 0) {
        pr_err("f2fs-casefold-fix: required BTF offsets missing\n");
        return -1;
    }

    kf_module_lookup = (typeof(kf_module_lookup))kallsyms_lookup_name("module_kallsyms_lookup_name");

    kf_utf8_casefold = (typeof(kf_utf8_casefold))kp_find_symbol("utf8_casefold");
    kf_utf8_strncasecmp_folded =
        (typeof(kf_utf8_strncasecmp_folded))kp_find_symbol("utf8_strncasecmp_folded");
    kf_generic_ci_match = (typeof(kf_generic_ci_match))kp_find_symbol("generic_ci_match");

    if (cf_layout == CF_LAYOUT_RECOMPUTE && !kf_utf8_casefold) {
        pr_err("f2fs-casefold-fix: symbol utf8_casefold missing\n");
        return -1;
    }
    if (!kf_generic_ci_match && !kf_utf8_strncasecmp_folded) {
        pr_err("f2fs-casefold-fix: no unicode compare helper available\n");
        return -1;
    }

    hooked_utf8_casefold = kf_utf8_casefold;
    hooked_utf8_strncasecmp_folded = kf_utf8_strncasecmp_folded;
    hooked_utf8_strncasecmp = kp_find_symbol("utf8_strncasecmp");
    hooked_utf8_casefold_hash = kp_find_symbol("utf8_casefold_hash");

    if (!hooked_utf8_casefold || !hooked_utf8_strncasecmp_folded || !hooked_utf8_strncasecmp) {
        pr_err("f2fs-casefold-fix: unicode symbols missing (cf=%p folded=%p cmp=%p)\n",
               hooked_utf8_casefold, hooked_utf8_strncasecmp_folded, hooked_utf8_strncasecmp);
        return -1;
    }
    r = (long)hook(hooked_utf8_casefold, (void *)replace_utf8_casefold, (void **)&orig_utf8_casefold);
    if (r != HOOK_NO_ERR) {
        pr_err("f2fs-casefold-fix: hook utf8_casefold failed: %ld\n", r);
        return -1;
    }
    r = (long)hook(hooked_utf8_strncasecmp_folded, (void *)replace_utf8_strncasecmp_folded,
                   (void **)&orig_utf8_strncasecmp_folded);
    if (r != HOOK_NO_ERR) {
        pr_err("f2fs-casefold-fix: hook utf8_strncasecmp_folded failed: %ld\n", r);
        goto out_casefold;
    }
    r = (long)hook(hooked_utf8_strncasecmp, (void *)replace_utf8_strncasecmp,
                   (void **)&orig_utf8_strncasecmp);
    if (r != HOOK_NO_ERR) {
        pr_err("f2fs-casefold-fix: hook utf8_strncasecmp failed: %ld\n", r);
        goto out_folded;
    }
    if (hooked_utf8_casefold_hash) {
        r = (long)hook(hooked_utf8_casefold_hash, (void *)replace_utf8_casefold_hash,
                       (void **)&orig_utf8_casefold_hash);
        if (r != HOOK_NO_ERR) {
            /* ext4-only helper. */
            pr_warn("f2fs-casefold-fix: hook utf8_casefold_hash failed: %ld\n", r);
            hooked_utf8_casefold_hash = NULL;
        }
    }

    hooked_find_target = kp_find_symbol("f2fs_find_target_dentry");
    if (!hooked_find_target) {
        pr_err("f2fs-casefold-fix: f2fs_find_target_dentry not found\n");
        goto out_cmp;
    }
    hooked_find_entry = kp_find_symbol("__f2fs_find_entry");
    if (!hooked_find_entry) {
        pr_err("f2fs-casefold-fix: __f2fs_find_entry not found\n");
        goto out_cmp;
    }

    r = (long)hook(hooked_find_target, (void *)replace_find_target, (void **)&orig_find_target);
    if (r != HOOK_NO_ERR) {
        pr_err("f2fs-casefold-fix: hook f2fs_find_target_dentry failed: %ld\n", r);
        hooked_find_target = NULL;
        goto out_cmp;
    }
    r = (long)hook(hooked_find_entry, (void *)replace_find_entry, (void **)&orig_find_entry);
    if (r != HOOK_NO_ERR) {
        pr_err("f2fs-casefold-fix: hook __f2fs_find_entry failed: %ld\n", r);
        unhook(hooked_find_target);
        hooked_find_target = NULL;
        hooked_find_entry = NULL;
        goto out_cmp;
    }

    pr_info("f2fs-casefold-fix: hooked utf8_casefold/strncasecmp/strncasecmp_folded%s "
            "and f2fs_find_target_dentry/__f2fs_find_entry, generic_ci_match=%d\n",
            hooked_utf8_casefold_hash ? "/casefold_hash" : "",
            kf_generic_ci_match ? 1 : 0);
    return 0;

out_cmp:
    if (hooked_utf8_casefold_hash) {
        unhook(hooked_utf8_casefold_hash);
        hooked_utf8_casefold_hash = NULL;
    }
    unhook(hooked_utf8_strncasecmp);
    hooked_utf8_strncasecmp = NULL;
out_folded:
    unhook(hooked_utf8_strncasecmp_folded);
    hooked_utf8_strncasecmp_folded = NULL;
out_casefold:
    unhook(hooked_utf8_casefold);
    hooked_utf8_casefold = NULL;
    return -1;
}

static long f2fs_casefold_fix_exit(void *reserved)
{
    (void)reserved;

    if (hooked_find_entry) {
        unhook(hooked_find_entry);
        hooked_find_entry = NULL;
    }
    if (hooked_find_target) {
        unhook(hooked_find_target);
        hooked_find_target = NULL;
    }
    if (hooked_utf8_casefold_hash) {
        unhook(hooked_utf8_casefold_hash);
        hooked_utf8_casefold_hash = NULL;
    }
    if (hooked_utf8_strncasecmp) {
        unhook(hooked_utf8_strncasecmp);
        hooked_utf8_strncasecmp = NULL;
    }
    if (hooked_utf8_strncasecmp_folded) {
        unhook(hooked_utf8_strncasecmp_folded);
        hooked_utf8_strncasecmp_folded = NULL;
    }
    if (hooked_utf8_casefold) {
        unhook(hooked_utf8_casefold);
        hooked_utf8_casefold = NULL;
    }
    pr_info("f2fs-casefold-fix: exit\n");
    return 0;
}

KPM_INIT(f2fs_casefold_fix_init);
KPM_EXIT(f2fs_casefold_fix_exit);
