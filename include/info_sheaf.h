/* SPDX-License-Identifier: MIT */
#ifndef INFO_SHEAF_H
#define INFO_SHEAF_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO LSH2 — Conditional Structural Sheaf Container (Pure Buffer C17)
 * ============================================================================ */

#define INFO_LSH1_MAGIC              UINT32_C(0x3148534C) /* "LSH1" LE */
#define INFO_LSH2_MAGIC              UINT32_C(0x3248534C) /* "LSH2" LE */
#define INFO_LSH1_HDR_BYTES          UINT32_C(24)
#define INFO_LSH2_HDR_BYTES          UINT32_C(28)

#define INFO_SHEAF_LANG_AUTO         UINT32_C(0)
#define INFO_SHEAF_LANG_RAW          UINT32_C(1)
#define INFO_SHEAF_LANG_C            UINT32_C(2)
#define INFO_SHEAF_LANG_LEAN         UINT32_C(3)

#define INFO_SHEAF_MODE_INF1_L0      UINT8_C(0)
#define INFO_SHEAF_MODE_COND_AGN     UINT8_C(1)
#define INFO_SHEAF_MODE_COND_KW_C    UINT8_C(2)
#define INFO_SHEAF_MODE_COND_KW_LEAN UINT8_C(3)

typedef struct {
    uint8_t mode_selected;
    size_t raw_bytes;
    size_t inf1_bytes;
    size_t packed_bytes;
    int64_t delta_vs_inf1;
    size_t cmp_skel_bytes;
    size_t cmp_ids_bytes;
    size_t cmp_syms_bytes;
    uint32_t num_syms;
    uint32_t num_slots;
    bool roundtrip_ok;
} info_sheaf_stats_t;

typedef struct {
    uint8_t version;
    uint8_t mode;
    uint32_t raw_len;
    uint64_t raw_fnv64;
    uint32_t skel_raw_len;
    uint32_t cskel_len;
    uint32_t cids_len;
    uint32_t csyms_len;
    uint32_t num_syms;
    bool has_symbol_fiber;
} info_lsh_info_t;

typedef struct {
    bool found;
    bool indexed_fast_path;
    uint32_t sym_id;
    uint32_t total_syms;
    uint32_t sym_len;
} info_lsh_query_t;

typedef struct {
    bool identical;
    bool fast_fiber_path;
    bool skel_identical;
    bool alpha_equivalent;
    uint32_t syms_a;
    uint32_t syms_b;
    uint32_t syms_shared;
    uint32_t syms_only_a;
    uint32_t syms_only_b;
    int64_t raw_delta_bytes;
    int64_t skel_delta_bytes;
    uint32_t skel_line_changes;
    char sample_removed[4][64];
    uint32_t num_sample_removed;
    char sample_added[4][64];
    uint32_t num_sample_added;
} info_lsh_diff_t;

bool info_sheaf_pack(const uint8_t *raw, size_t raw_len, uint32_t lang_hint,
                     const char *filename_hint, uint8_t **out_buf, size_t *out_len,
                     info_sheaf_stats_t *out_stats);

bool info_sheaf_unpack(const uint8_t *pkg, size_t pkg_len, uint8_t **out_buf, size_t *out_len);

bool info_lsh_inspect(const uint8_t *pkg, size_t pkg_len, info_lsh_info_t *out_info);

bool info_lsh_query_sym(const uint8_t *pkg, size_t pkg_len, const char *sym,
                        info_lsh_query_t *out_res);

bool info_lsh_diff(const uint8_t *pkg_a, size_t len_a, const uint8_t *pkg_b, size_t len_b,
                   info_lsh_diff_t *out_diff);

#ifdef __cplusplus
}
#endif

#endif /* INFO_SHEAF_H */
