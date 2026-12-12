#!/usr/bin/env python3
"""Minimal MDL & .infp v2 regression check for INFO."""

from __future__ import annotations

import hashlib
import json
import lzma
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INFO_BIN = ROOT / "build" / "info"
DECOMP_BIN = ROOT / "build" / "info_decomp"
EXPORT_SCRIPT = ROOT / "tools" / "lean_expr_export.lean"
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from info_lean_distill import find_lean_bin  # type: ignore  # noqa: E402
from info_proof_codec import (  # type: ignore  # noqa: E402
    INFP_VERSION_2,
    canonical_dag_sha256,
    pack_dag_to_infp,
    unpack_infp_to_dag,
)


def _eval_bpb(path: Path, out_json: Path) -> float:
    subprocess.run(
        [str(INFO_BIN), "eval-bpb", str(path), "--out-json", str(out_json)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    d = json.loads(out_json.read_text(encoding="utf-8"))
    return (float(d["total_bits_q12"]) / 4096.0) / max(1, int(d["orig_bytes"]))


def main() -> int:
    assert INFO_BIN.is_file(), f"Missing {INFO_BIN}"
    assert DECOMP_BIN.is_file(), f"Missing {DECOMP_BIN}"

    with tempfile.TemporaryDirectory(prefix="info_mdl_reg_") as td:
        tdir = Path(td)

        # 1. MDL discrimination + compress/info_decomp bit-exact roundtrip
        s_val = 0x5ACE1
        lfsr = bytearray(4096)
        for i in range(4096):
            b = 0
            for _ in range(8):
                nxt = ((s_val >> 0) ^ (s_val >> 5)) & 1
                s_val = ((s_val >> 1) | (nxt << 22)) & 0x7FFFFF
                b = (b << 1) | nxt
            lfsr[i] = b
        rand_like = b"".join(hashlib.sha256(i.to_bytes(4, "little")).digest() for i in range(128))

        p_lfsr = tdir / "lfsr.bin"
        p_rand = tdir / "rand.bin"
        p_comp = tdir / "lfsr.inf1"
        p_dec = tdir / "lfsr.dec"
        p_lfsr.write_bytes(bytes(lfsr))
        p_rand.write_bytes(rand_like)

        bpb_lfsr = _eval_bpb(p_lfsr, tdir / "lfsr.json")
        bpb_rand = _eval_bpb(p_rand, tdir / "rand.json")
        assert bpb_lfsr < 1.0, f"Expected LFSR bpb < 1.0, got {bpb_lfsr}"
        assert bpb_rand > 7.5, f"Expected random bpb > 7.5, got {bpb_rand}"

        subprocess.run([str(INFO_BIN), "compress", str(p_lfsr), str(p_comp)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([str(DECOMP_BIN), str(p_comp), str(p_dec)], check=True, stdout=subprocess.DEVNULL)
        assert p_dec.read_bytes() == bytes(lfsr), "info_decomp roundtrip mismatch"

        # 2. .infp v2 Proof-DAG export -> pack -> info_decomp SHA-256 verification on Info.Theory
        lean_bin = find_lean_bin()
        lpath = f"{ROOT / 'build' / 'lean'}:{ROOT.parent / 'FLOW' / 'build' / 'lean'}"
        dag_path = tdir / "Info.Theory.dag.json"
        infp_path = tdir / "Info.Theory.v2.infp"
        env = dict(os.environ)
        env["LEAN_PATH"] = lpath
        subprocess.run(
            [lean_bin, "--run", str(EXPORT_SCRIPT), "export-dag", "Info.Theory", "Info", str(dag_path), lpath],
            cwd=str(ROOT),
            env=env,
            check=True,
            stdout=subprocess.DEVNULL,
        )
        raw_bytes = dag_path.read_bytes()
        dag = json.loads(raw_bytes.decode("utf-8"))
        orig_sha = canonical_dag_sha256(dag).hex()
        lzma_bytes = len(lzma.compress(raw_bytes, preset=9))
        meta = pack_dag_to_infp(dag, infp_path, INFO_BIN, len(raw_bytes), version=INFP_VERSION_2)
        dec_dag, dec_sha = unpack_infp_to_dag(infp_path, DECOMP_BIN)
        assert dec_sha == orig_sha and dec_dag["stats"] == dag["stats"]
        assert meta["infp_bytes"] < lzma_bytes < len(raw_bytes)

        print(
            f"[INFO-MDL-REG] PASS | lfsr={bpb_lfsr:.4f} bpb rand={bpb_rand:.4f} bpb | "
            f"Info.Theory dag={len(raw_bytes)}B -> lzma9={lzma_bytes}B -> .infp_v2={meta['infp_bytes']}B (SHA256 OK)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
