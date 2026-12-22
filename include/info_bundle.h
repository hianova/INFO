/* SPDX-License-Identifier: MIT */
#ifndef INFO_BUNDLE_H
#define INFO_BUNDLE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO LSHB v1 — Multi-File Structural Bundle & Global Symbol Index Fiber
 * ============================================================================ */

#define INFO_LSHB_MAGIC            UINT32_C(0x4248534C) /* "LSHB" LE */
#define INFO_LSHB_VERSION          UINT16_C(1)
#define INFO_LSHB_HDR_BYTES        UINT32_C(64)
#define INFO_LSHB_FILE_REC_BYTES   UINT32_C(24)
#define INFO_LSHB_CHUNK_REC_BYTES  UINT32_C(8)
#define INFO_LSHB_CHUNK_BYTES      UINT32_C(65536)
#define INFO_LSHB_MAX_FILE_BYTES   (UINT32_C(16) * UINT32_C(1024) * UINT32_C(1024))
#define INFO_LSHB_MAX_BUNDLE_BYTES (UINT32_C(128) * UINT32_C(1024) * UINT32_C(1024))
#define INFO_LSHB_MAX_FILES        UINT32_C(4096)
#define INFO_LSHB_MAX_PATH_LEN     UINT32_C(256)
#define INFO_LSHB_MAX_SYMS         UINT32_C(65536)
#define INFO_LSHB_MAX_QUERY_HITS   UINT32_C(128)
#define INFO_LSHB_MAX_DIFF_FILES   UINT32_C(128)

#define INFO_LSHB_CODEC_RAW        UINT8_C(0)
#define INFO_LSHB_CODEC_LSH2       UINT8_C(1)
#define INFO_LSHB_CODEC_INF1       UINT8_C(2)

#define INFO_LSHB_FILE_TEXT        UINT16_C(1)

#define INFO_BUNDLE_IDX_COMPACT    0U
#define INFO_BUNDLE_IDX_FAST       1U

typedef struct {
    uint32_t num_files;
    uint32_t num_chunks;
    uint32_t num_lsh2_chunks;
    uint32_t num_inf1_chunks;
    uint32_t num_raw_chunks;
    uint32_t num_global_syms;
    size_t raw_bytes;
    size_t payload_bytes;
    size_t sym_idx_raw_bytes;
    size_t sym_idx_cmp_bytes;
    size_t manifest_bytes;
    size_t bundle_bytes;
    uint64_t bundle_fnv64;
} info_bundle_stats_t;

typedef struct {
    bool found;
    uint32_t match_count;
    uint32_t total_match_count;
    uint32_t total_global_syms;
    uint32_t sym_idx_cmp_bytes;
    uint32_t file_chunks_decompressed;
    uint64_t elapsed_us;
    char paths[INFO_LSHB_MAX_QUERY_HITS][INFO_LSHB_MAX_PATH_LEN];
} info_bundle_query_t;

typedef struct {
    char path[INFO_LSHB_MAX_PATH_LEN];
    bool alpha_equivalent;
    bool structural_change;
    uint32_t chunks_total;
    uint32_t chunks_changed;
    uint32_t skel_line_changes;
    uint32_t syms_only_a;
    uint32_t syms_only_b;
    int64_t raw_delta_bytes;
} info_bundle_mod_t;

typedef struct {
    bool identical;
    uint32_t files_a;
    uint32_t files_b;
    uint32_t unchanged_count;
    uint32_t added_count;
    uint32_t removed_count;
    uint32_t modified_count;
    uint32_t alpha_equiv_count;
    uint32_t structural_count;
    uint32_t added_stored;
    uint32_t removed_stored;
    uint32_t modified_stored;
    char added_paths[INFO_LSHB_MAX_DIFF_FILES][INFO_LSHB_MAX_PATH_LEN];
    char removed_paths[INFO_LSHB_MAX_DIFF_FILES][INFO_LSHB_MAX_PATH_LEN];
    info_bundle_mod_t modified[INFO_LSHB_MAX_DIFF_FILES];
} info_bundle_diff_t;

/* Pure buffer operations (zero POSIX filesystem calls) */
bool info_bundle_inspect(const uint8_t *bundle_buf, size_t bundle_len, bool verify_payload_hash,
                         info_bundle_stats_t *out_stats);

bool info_bundle_query_sym(const uint8_t *bundle_buf, size_t bundle_len, const char *sym,
                           info_bundle_query_t *out_res);

bool info_bundle_diff(const uint8_t *buf_a, size_t len_a, const uint8_t *buf_b, size_t len_b,
                      info_bundle_diff_t *out_diff);

/* POSIX directory packing/unpacking operations */
bool info_bundle_pack_dir(const char *dir_path, uint8_t **out_buf, size_t *out_len,
                          info_bundle_stats_t *out_stats);

bool info_bundle_pack_dir_ex(const char *dir_path, uint32_t idx_mode, uint8_t **out_buf,
                             size_t *out_len, info_bundle_stats_t *out_stats);

bool info_bundle_unpack_dir(const uint8_t *bundle_buf, size_t bundle_len, const char *out_dir);

#ifdef __cplusplus
}
#endif

#endif /* INFO_BUNDLE_H */
