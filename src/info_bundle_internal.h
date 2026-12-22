/* SPDX-License-Identifier: MIT */
#ifndef INFO_BUNDLE_INTERNAL_H
#define INFO_BUNDLE_INTERNAL_H

#include "info_bundle.h"

#include "info.h"

#define INFO_LSHB_INT_MIN_IDENT    3U
#define INFO_LSHB_INT_MAX_IDENT    128U
#define INFO_LSHB_INT_SYM_HDR      8U
#define INFO_LSHB_INT_SMALL_THRESH 1024U

typedef struct {
    uint16_t idx_mode;
    uint32_t num_files;
    uint32_t num_chunks;
    uint32_t path_pool_len;
    uint32_t sym_idx_raw_len;
    uint32_t sym_idx_cmp_len;
    uint32_t num_global_syms;
    uint64_t total_raw_bytes;
    uint64_t data_len;
    uint64_t manifest_fnv64;
    uint64_t bundle_fnv64;
    const uint8_t *file_tbl;
    const uint8_t *chunk_tbl;
    const uint8_t *path_pool;
    const uint8_t *sym_idx_ptr;
    const uint8_t *data_ptr;
} info_bundle_view_t;

typedef struct {
    uint32_t path_off;
    uint16_t path_len;
    uint16_t flags;
    uint32_t raw_len;
    uint32_t chunk_count;
    uint64_t raw_fnv64;
} info_bundle_view_file_t;

void info_bundle__wr_u16_le(uint8_t *p, uint16_t v);
uint16_t info_bundle__rd_u16_le(const uint8_t *p);
void info_bundle__wr_u32_le(uint8_t *p, uint32_t v);
uint32_t info_bundle__rd_u32_le(const uint8_t *p);
bool info_bundle__check_safe_rel_path(const char *rel, size_t len);
bool info_bundle__inf1_pack_chunk(info_codec_ws_t *ws, const uint8_t *src, size_t len,
                                  uint8_t **out_cmp, size_t *out_len);
bool info_bundle__inf1_unpack_buf(info_codec_ws_t *ws, const uint8_t *cmp, size_t cmp_len,
                                  size_t expected_len, uint8_t **out_raw, size_t *out_len);
bool info_bundle__unpack_one_chunk(info_codec_ws_t *ws, uint8_t codec, const uint8_t *cdata,
                                   size_t cmp_len, uint32_t exp_raw_len, uint8_t *dst);
info_bundle_view_file_t info_bundle__view_get_file(const info_bundle_view_t *v, uint32_t fid);
bool info_bundle__parse_view(const uint8_t *buf, size_t len, bool verify_payload_hash,
                             info_bundle_view_t *out);

#endif /* INFO_BUNDLE_INTERNAL_H */
