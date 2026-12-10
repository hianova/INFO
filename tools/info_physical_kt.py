#!/usr/bin/env python3
"""Physical-cost Levin Kt & Law-Discovery MDL evaluator for INFO.

Reuses built Ring-0 binaries (`build/info` and standalone zero-heap `build/info_decomp`)
to enforce full two-part accounting `|M_decomp| + |p|` (anti-gerrymandering), add
Levin `Kt` decode-time cost `+ ceil(log2(decode_ns))`, and evaluate whether a candidate
physical law genuinely compresses experimental data below raw reference complexity.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
INFO_BIN = REPO_ROOT / "build" / "info"
DECOMP_BIN = REPO_ROOT / "build" / "info_decomp"


def ceil_log2(n: int) -> int:
    """Exact integer ceil(log2(max(1, n)))."""
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _require_binaries() -> None:
    if not INFO_BIN.is_file():
        raise FileNotFoundError(f"Missing INFO binary: {INFO_BIN} (run `make` first)")
    if not DECOMP_BIN.is_file():
        raise FileNotFoundError(f"Missing standalone decompressor: {DECOMP_BIN} (run `make` first)")


def _gen_lfsr23(init_state: int, nbytes: int) -> bytes:
    """Deterministic LFSR-23 bitstream matching INFO's algebraic induction benchmark."""
    s = init_state & 0x7FFFFF
    if s == 0:
        s = 0x5ACE1
    out = bytearray(nbytes)
    for i in range(nbytes):
        bv = 0
        for _ in range(8):
            nxt = ((s >> 0) ^ (s >> 5)) & 1
            s = ((s >> 1) | (nxt << 22)) & 0x7FFFFF
            bv = (bv << 1) | nxt
        out[i] = bv
    return bytes(out)


def _gen_xorshift32(seed: int, nbytes: int) -> bytes:
    """Deterministic pseudorandom sequence not modeled as an INFO built-in primitive."""
    state = seed & 0xFFFFFFFF
    if state == 0:
        state = 0x20261127
    out = bytearray(nbytes)
    for i in range(0, nbytes, 4):
        state ^= (state << 13) & 0xFFFFFFFF
        state ^= (state >> 17) & 0xFFFFFFFF
        state ^= (state << 5) & 0xFFFFFFFF
        block = state.to_bytes(4, "little")
        take = min(4, nbytes - i)
        out[i : i + take] = block[:take]
    return bytes(out)


def _run_checked(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, check=True, capture_output=True, text=True)


def eval_kt(input_path: Path, *, no_alg: bool = False) -> dict[str, Any]:
    """Evaluate two-part Hutter Total and Levin Kt physical cost via `build/info` + `build/info_decomp`."""
    _require_binaries()
    src = Path(input_path)
    if not src.is_file():
        raise FileNotFoundError(f"Input file not found: {src}")

    raw_bytes = src.stat().st_size
    decomp_bytes = DECOMP_BIN.stat().st_size
    src_sha256 = _sha256_file(src)

    with tempfile.TemporaryDirectory(prefix="info_kt_") as tmp:
        tmp_dir = Path(tmp)
        inf_path = tmp_dir / "payload.inf"
        out_path = tmp_dir / "restored.bin"

        comp_cmd = [str(INFO_BIN), "compress", str(src), str(inf_path)]
        if no_alg:
            comp_cmd.append("--no-alg")
        _run_checked(comp_cmd)

        t0 = time.perf_counter_ns()
        _run_checked([str(DECOMP_BIN), str(inf_path), str(out_path)])
        decode_ns = max(1, time.perf_counter_ns() - t0)

        restored_sha256 = _sha256_file(out_path)
        sha256_exact = restored_sha256 == src_sha256
        if not sha256_exact:
            raise RuntimeError(f"SHA-256 mismatch on decompressed payload for {src}")

        payload_bytes = inf_path.stat().st_size

    hutter_total_bytes = decomp_bytes + payload_bytes
    hutter_total_bits = 8 * hutter_total_bytes
    time_penalty_bits = ceil_log2(decode_ns)
    levin_kt_bits = hutter_total_bits + time_penalty_bits

    # Gerrymandered specialized machine hard-codes `raw_bytes` into machine hardware
    # and emits it with a 1-byte trigger payload (paying |M'| = |M| + raw_bytes).
    gerry_machine_bytes = decomp_bytes + raw_bytes
    gerry_payload_bytes = 1
    gerry_total_bytes = gerry_machine_bytes + gerry_payload_bytes
    gerry_total_bits = 8 * gerry_total_bytes

    return {
        "schema": "info.physical_kt.v1",
        "input": str(src),
        "no_alg": no_alg,
        "raw_bytes": raw_bytes,
        "decomp_bytes": decomp_bytes,
        "payload_bytes": payload_bytes,
        "hutter_total_bytes": hutter_total_bytes,
        "hutter_total_bits": hutter_total_bits,
        "decode_ns": decode_ns,
        "time_penalty_bits": time_penalty_bits,
        "levin_kt_bits": levin_kt_bits,
        "sha256_exact": sha256_exact,
        "gerry_total_bytes": gerry_total_bytes,
        "gerry_total_bits": gerry_total_bits,
        "beats_gerrymandered": (hutter_total_bytes < gerry_total_bytes) if payload_bytes < raw_bytes else False,
    }


def eval_law_mdl(raw_data: bytes, law_spec_data: bytes, residual_data: bytes) -> dict[str, Any]:
    """Judge whether candidate physical law L passes strict `|L| + C(residual) < C(raw)` MDL breakeven."""
    _require_binaries()
    l_law_bytes = len(law_spec_data)

    with tempfile.TemporaryDirectory(prefix="info_law_") as tmp:
        tmp_dir = Path(tmp)
        raw_p = tmp_dir / "raw.bin"
        raw_inf = tmp_dir / "raw.inf"
        res_p = tmp_dir / "residual.bin"
        res_inf = tmp_dir / "residual.inf"

        with raw_p.open("wb") as fh:
            fh.write(raw_data)
        with res_p.open("wb") as fh:
            fh.write(residual_data)

        _run_checked([str(INFO_BIN), "compress", str(raw_p), str(raw_inf)])
        _run_checked([str(INFO_BIN), "compress", str(res_p), str(res_inf)])

        c_raw_bytes = raw_inf.stat().st_size
        c_res_bytes = res_inf.stat().st_size

    combined_bytes = l_law_bytes + c_res_bytes
    net_gain_bytes = c_raw_bytes - combined_bytes
    verdict = "VERIFIED_LAW" if combined_bytes < c_raw_bytes else "GERRYMANDERED_OVERFIT"

    return {
        "schema": "info.law_mdl.v1",
        "raw_bytes": len(raw_data),
        "c_raw_bytes": c_raw_bytes,
        "l_law_bytes": l_law_bytes,
        "c_res_bytes": c_res_bytes,
        "combined_bytes": combined_bytes,
        "net_gain_bytes": net_gain_bytes,
        "verdict": verdict,
    }


def run_selftest() -> dict[str, Any]:
    """Run deterministic anti-gerrymandering, Levin Kt, and Law-MDL breakeven selftests."""
    _require_binaries()

    with tempfile.TemporaryDirectory(prefix="info_phys_selftest_") as tmp:
        lfsr_path = Path(tmp) / "lfsr23_64k.bin"
        with lfsr_path.open("wb") as fh:
            fh.write(_gen_lfsr23(0x5ACE1, 65536))

        kt_alg = eval_kt(lfsr_path, no_alg=False)
        kt_no_alg = eval_kt(lfsr_path, no_alg=True)

    assert kt_alg["sha256_exact"] is True
    assert kt_no_alg["sha256_exact"] is True
    assert kt_alg["beats_gerrymandered"] is True
    assert kt_alg["hutter_total_bits"] < kt_no_alg["hutter_total_bits"]
    assert kt_alg["levin_kt_bits"] < kt_no_alg["levin_kt_bits"]
    assert kt_alg["levin_kt_bits"] < kt_alg["gerry_total_bits"]

    # Deterministic observation = external Xorshift32 generator + sparse low-amplitude noise.
    n = 16384
    signal = _gen_xorshift32(0x20261127, n)
    true_noise = bytearray(n)
    for i in range(0, n, 256):
        true_noise[i] = 1
    observed = bytes((signal[i] ^ true_noise[i]) for i in range(n))

    compact_law_spec = json.dumps(
        {"law": "xorshift32", "seed": "0x20261127", "n": n}, separators=(",", ":")
    ).encode("utf-8")
    law_pass = eval_law_mdl(observed, compact_law_spec, bytes(true_noise))

    # Overfit "law" memorizes the entire observed dataset inside the law specification.
    overfit_law_spec = b'{"lookup":"' + observed.hex().encode("ascii") + b'"}'
    law_fail = eval_law_mdl(observed, overfit_law_spec, b"\x00" * n)

    assert law_pass["verdict"] == "VERIFIED_LAW" and law_pass["net_gain_bytes"] > 0
    assert law_fail["verdict"] == "GERRYMANDERED_OVERFIT" and law_fail["net_gain_bytes"] < 0

    # Generative prior amortization: Turbo-DDCM (~8 GB weights, 5.1 KB stream, ~320 s decode)
    # vs conventional codec (2.9 MB stream, ~100 ms decode) & compact INFO decomp (51 KB, ms decode)
    ddcm_vs_h264 = eval_prior_amortize(
        model_bytes=8_000_000_000,
        payload_bytes=5_116,
        decode_ns=320_000_000_000,
        baseline_model_bytes=10_000_000,
        baseline_payload_bytes=2_900_000,
        baseline_decode_ns=100_000_000,
        side_info_bytes=256,
    )
    assert ddcm_vs_h264["single_clip_beats_hutter"] is False
    assert ddcm_vs_h264["n_clips_hutter"] is not None and ddcm_vs_h264["n_clips_hutter"] > 2500

    compact_vs_raw = eval_prior_amortize(
        model_bytes=int(kt_alg["decomp_bytes"]),
        payload_bytes=161,
        decode_ns=1_000_000,
        baseline_model_bytes=1_024,
        baseline_payload_bytes=4_096,
        baseline_decode_ns=100_000,
    )
    assert compact_vs_raw["n_clips_hutter"] is not None and compact_vs_raw["n_clips_hutter"] <= 20

    return {
        "schema": "info.physical_kt.selftest.v1",
        "all_ok": True,
        "kt_alg": kt_alg,
        "kt_no_alg_bits": {
            "hutter_total_bits": kt_no_alg["hutter_total_bits"],
            "levin_kt_bits": kt_no_alg["levin_kt_bits"],
            "payload_bytes": kt_no_alg["payload_bytes"],
        },
        "law_verified": law_pass,
        "law_overfit": law_fail,
        "prior_amortize_ddcm": ddcm_vs_h264,
        "prior_amortize_compact": compact_vs_raw,
    }


def eval_prior_amortize(
    model_bytes: int,
    payload_bytes: int,
    decode_ns: int,
    baseline_model_bytes: int,
    baseline_payload_bytes: int,
    baseline_decode_ns: int,
    side_info_bytes: int = 0,
) -> dict[str, Any]:
    """Compute Hutter Total & Levin Kt breakeven clip counts for shared generative priors."""
    per_clip_save_bytes = baseline_payload_bytes - (payload_bytes + side_info_bytes)
    model_delta_bytes = model_bytes - baseline_model_bytes

    if model_delta_bytes <= 0:
        n_clips_hutter: int | None = 1
    elif per_clip_save_bytes > 0:
        n_clips_hutter = 1 + (model_delta_bytes // per_clip_save_bytes)
    else:
        n_clips_hutter = None

    time_penalty_delta_bits = ceil_log2(max(1, decode_ns)) - ceil_log2(max(1, baseline_decode_ns))
    net_per_clip_kt_bits = 8 * per_clip_save_bytes - time_penalty_delta_bits
    if model_delta_bytes <= 0 and net_per_clip_kt_bits > 0:
        n_clips_levin_kt: int | None = 1
    elif net_per_clip_kt_bits > 0 and model_delta_bytes > 0:
        n_clips_levin_kt = 1 + ((8 * model_delta_bytes) // net_per_clip_kt_bits)
    else:
        n_clips_levin_kt = None

    single_hutter = (model_bytes + payload_bytes + side_info_bytes) < (
        baseline_model_bytes + baseline_payload_bytes
    )
    single_kt = (
        8 * (model_bytes + payload_bytes + side_info_bytes) + ceil_log2(max(1, decode_ns))
    ) < (8 * (baseline_model_bytes + baseline_payload_bytes) + ceil_log2(max(1, baseline_decode_ns)))

    return {
        "schema": "info.prior_amortize.v1",
        "model_bytes": model_bytes,
        "payload_bytes": payload_bytes,
        "side_info_bytes": side_info_bytes,
        "baseline_model_bytes": baseline_model_bytes,
        "baseline_payload_bytes": baseline_payload_bytes,
        "per_clip_save_bytes": per_clip_save_bytes,
        "model_delta_bytes": model_delta_bytes,
        "time_penalty_delta_bits": time_penalty_delta_bits,
        "n_clips_hutter": n_clips_hutter,
        "n_clips_levin_kt": n_clips_levin_kt,
        "single_clip_beats_hutter": single_hutter,
        "single_clip_beats_levin_kt": single_kt,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="INFO Physical-Cost Levin Kt & Law-Discovery MDL Evaluator"
    )
    sub = parser.add_subparsers(dest="cmd")

    p_kt = sub.add_parser("eval-kt", help="Evaluate Hutter Total and Levin Kt bits for a file")
    p_kt.add_argument("input", type=Path)
    p_kt.add_argument("--no-alg", action="store_true", help="Disable algorithmic induction experts")

    p_law = sub.add_parser("law-mdl", help="Evaluate |law| + C(residual) < C(raw) MDL breakeven")
    p_law.add_argument("raw", type=Path)
    p_law.add_argument("law", type=Path)
    p_law.add_argument("residual", type=Path)

    p_am = sub.add_parser(
        "prior-amortize",
        help="Compute generative-prior Hutter Total & Levin Kt breakeven clip counts",
    )
    p_am.add_argument("--model-bytes", type=int, required=True)
    p_am.add_argument("--payload-bytes", type=int, required=True)
    p_am.add_argument("--decode-ns", type=int, required=True)
    p_am.add_argument("--base-model-bytes", type=int, required=True)
    p_am.add_argument("--base-payload-bytes", type=int, required=True)
    p_am.add_argument("--base-decode-ns", type=int, required=True)
    p_am.add_argument("--side-info-bytes", type=int, default=0)

    parser.add_argument("--selftest", action="store_true", help="Run built-in physical Kt selftest")

    args = parser.parse_args(argv)
    if args.selftest:
        res = run_selftest()
        print(json.dumps(res, indent=2))
        return 0 if res.get("all_ok") else 1

    if args.cmd == "eval-kt":
        res = eval_kt(args.input, no_alg=args.no_alg)
        print(json.dumps(res, indent=2))
        return 0 if res.get("sha256_exact") else 1

    if args.cmd == "law-mdl":
        with args.raw.open("rb") as fh_r, args.law.open("rb") as fh_l, args.residual.open("rb") as fh_e:
            res = eval_law_mdl(fh_r.read(), fh_l.read(), fh_e.read())
        print(json.dumps(res, indent=2))
        return 0

    if args.cmd == "prior-amortize":
        res = eval_prior_amortize(
            model_bytes=args.model_bytes,
            payload_bytes=args.payload_bytes,
            decode_ns=args.decode_ns,
            baseline_model_bytes=args.base_model_bytes,
            baseline_payload_bytes=args.base_payload_bytes,
            baseline_decode_ns=args.base_decode_ns,
            side_info_bytes=args.side_info_bytes,
        )
        print(json.dumps(res, indent=2))
        return 0

    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
