/* SPDX-License-Identifier: MIT */
#include "info_cond_ring0.h"

/* Zero-libc, freestanding Pure-GPR implementations. */

static void cond_zero_u32(uint32_t *dst, size_t count) {
    for (size_t i = 0U; i < count; i++) {
        dst[i] = UINT32_C(0);
    }
}

static void cond_shift_right_u32(uint32_t *arr, size_t count) {
    for (size_t i = count; i > 0U; i--) {
        arr[i] = arr[i - 1U];
    }
}

static uint32_t cond_mix_u32(uint32_t a, uint32_t b) {
    uint32_t h = a ^ (b + UINT32_C(0x9E3779B9) + (a << 6U) + (a >> 2U));
    h ^= h >> 16U;
    h *= UINT32_C(0x7FEB352D);
    h ^= h >> 15U;
    return h;
}

static void cond_lru4_push(uint32_t lru[4], uint32_t id) {
    uint32_t pos = 3U;
    for (uint32_t i = 0U; i < 4U; i++) {
        if (lru[i] == id) {
            pos = i;
            break;
        }
    }
    for (uint32_t i = pos; i > 0U; i--) {
        lru[i] = lru[i - 1U];
    }
    lru[0] = id;
}

static void cond_push_cand(info_cond_ws_t *cws, uint32_t cid, uint32_t num_seen,
                           uint32_t short_ids[INFO_COND_SHORTLIST_MAX], uint32_t *io_n) {
    if (cid >= num_seen || cid >= INFO_COND_MAX_SYMS || *io_n >= INFO_COND_SHORTLIST_MAX) {
        return;
    }
    if (cws->seen_mark[cid] == cws->mark_gen) {
        return;
    }
    cws->seen_mark[cid] = cws->mark_gen;
    short_ids[(*io_n)++] = cid;
}

uint32_t info_skel_ctx_hash(const uint8_t *skel, size_t skel_len, size_t pos) {
    if (skel == NULL) {
        return UINT32_C(0);
    }
    uint32_t h = UINT32_C(0x811C9DC5);
    for (uint32_t back = 4U; back >= 1U; back--) {
        uint32_t b = (pos >= (size_t)back && (pos - (size_t)back) < skel_len)
                         ? (uint32_t)skel[pos - (size_t)back]
                         : UINT32_C(0);
        h ^= b;
        h *= UINT32_C(0x01000193);
    }
    for (size_t fwd = 1U; fwd <= 2U; fwd++) {
        uint32_t b =
            (pos < skel_len && (skel_len - pos) > fwd) ? (uint32_t)skel[pos + fwd] : UINT32_C(0);
        h ^= b;
        h *= UINT32_C(0x01000193);
    }
    return h;
}

void info_cond_ws_reset(info_cond_ws_t *cws) {
    if (cws == NULL) {
        return;
    }
    for (uint32_t i = 0U; i < INFO_COND_TRI_SIZE; i++) {
        cws->tri_last[i] = UINT32_MAX;
    }
    for (uint32_t i = 0U; i < INFO_COND_BI_SIZE; i++) {
        cws->bi_last[i] = UINT32_MAX;
    }
    for (uint32_t i = 0U; i < INFO_COND_SKEL_LRU_SIZE; i++) {
        for (uint32_t j = 0U; j < 4U; j++) {
            cws->skel_lru[i][j] = UINT32_MAX;
        }
    }
    for (uint32_t i = 0U; i < INFO_COND_MAX_SYMS; i++) {
        for (uint32_t j = 0U; j < 4U; j++) {
            cws->bi_lru[i][j] = UINT32_MAX;
        }
        cws->g_mtf[i] = UINT32_C(0);
        cws->seen_mark[i] = UINT32_C(0);
    }
    cws->mark_gen = UINT32_C(0);
}

void info_cond_build_shortlist(info_cond_ws_t *cws, uint32_t ctx, uint32_t prev2, uint32_t prev1,
                               uint32_t num_seen, uint32_t short_ids[INFO_COND_SHORTLIST_MAX],
                               uint32_t *out_n) {
    if (out_n != NULL) {
        *out_n = UINT32_C(0);
    }
    if (cws == NULL || short_ids == NULL || out_n == NULL) {
        return;
    }
    cws->mark_gen = cws->mark_gen + UINT32_C(1);
    if (cws->mark_gen == UINT32_C(0)) {
        cond_zero_u32(cws->seen_mark, INFO_COND_MAX_SYMS);
        cws->mark_gen = UINT32_C(1);
    }
    uint32_t n = UINT32_C(0);
    if (prev2 != UINT32_MAX && prev1 != UINT32_MAX) {
        uint32_t tri_idx =
            cond_mix_u32(cond_mix_u32(prev2, prev1), ctx) & (INFO_COND_TRI_SIZE - 1U);
        cond_push_cand(cws, cws->tri_last[tri_idx], num_seen, short_ids, &n);
    }
    if (prev1 != UINT32_MAX) {
        uint32_t bi_idx = cond_mix_u32(prev1, ctx) & (INFO_COND_BI_SIZE - 1U);
        cond_push_cand(cws, cws->bi_last[bi_idx], num_seen, short_ids, &n);
    }
    uint32_t sc = ctx & (INFO_COND_SKEL_LRU_SIZE - 1U);
    for (uint32_t j = 0U; j < 4U; j++) {
        cond_push_cand(cws, cws->skel_lru[sc][j], num_seen, short_ids, &n);
    }
    if (prev1 < INFO_COND_MAX_SYMS) {
        for (uint32_t j = 0U; j < 4U; j++) {
            cond_push_cand(cws, cws->bi_lru[prev1][j], num_seen, short_ids, &n);
        }
    }
    *out_n = n;
}

void info_cond_update_state(info_cond_ws_t *cws, uint32_t ctx, uint32_t prev2, uint32_t prev1,
                            uint32_t id, uint32_t num_seen_before, bool is_new) {
    if (cws == NULL || id >= INFO_COND_MAX_SYMS) {
        return;
    }
    if (prev2 != UINT32_MAX && prev1 != UINT32_MAX) {
        uint32_t tri_idx =
            cond_mix_u32(cond_mix_u32(prev2, prev1), ctx) & (INFO_COND_TRI_SIZE - 1U);
        cws->tri_last[tri_idx] = id;
    }
    if (prev1 != UINT32_MAX) {
        uint32_t bi_idx = cond_mix_u32(prev1, ctx) & (INFO_COND_BI_SIZE - 1U);
        cws->bi_last[bi_idx] = id;
        if (prev1 < INFO_COND_MAX_SYMS) {
            cond_lru4_push(cws->bi_lru[prev1], id);
        }
    }
    cond_lru4_push(cws->skel_lru[ctx & (INFO_COND_SKEL_LRU_SIZE - 1U)], id);
    if (is_new) {
        if (num_seen_before > UINT32_C(0) && num_seen_before < INFO_COND_MAX_SYMS) {
            cond_shift_right_u32(cws->g_mtf, (size_t)num_seen_before);
        }
        cws->g_mtf[0] = id;
    } else {
        uint32_t limit =
            (num_seen_before <= INFO_COND_MAX_SYMS) ? num_seen_before : INFO_COND_MAX_SYMS;
        uint32_t r = UINT32_C(0);
        while (r < limit && cws->g_mtf[r] != id) {
            r++;
        }
        if (r > UINT32_C(0) && r < limit) {
            cond_shift_right_u32(cws->g_mtf, (size_t)r);
            cws->g_mtf[0] = id;
        }
    }
}
