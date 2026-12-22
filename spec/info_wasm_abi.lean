-- SPDX-License-Identifier: MIT
-- INFO WASM Flat POD ABI Specification (Pure-Init Lean 4, zero imports).
-- Single source of truth for C17 (_Static_assert) and ES Module DataView bindings
-- emitted via `flow pod emit` for info_eval.wasm.

namespace InfoWasmAbi

-- Flat evaluation result buffer (32 bytes, 8-byte aligned, zero implicit padding).
structure InfoEvalResult where
  cur_bits_q12 : UInt64
  cond_bits_q12 : UInt64
  max_surprise_q12 : UInt64
  alg_hits : UInt32
  match_hits : UInt32
  deriving Repr, DecidableEq

end InfoWasmAbi
