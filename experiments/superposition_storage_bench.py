#!/usr/bin/env python3
"""Falsifiable Superposition Storage Benchmark for INFO:
Dual-Basis Unitary MDL (ISP1), INF1 baseline, ISP1+INF1 composition,
Holevo/Pigeonhole PRNG ceiling, Interference Frame Memory, and AME(4,6) Holographic Erasure.
"""

from __future__ import annotations

import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INFO_BIN = ROOT / "build" / "info"
DECOMP_BIN = ROOT / "build" / "info_decomp"


def _parity6(v: int) -> int:
    x = v & 0x3F
    x ^= x >> 4
    x ^= x >> 2
    x ^= x >> 1
    return x & 1


def gen_walsh_sparse_4k() -> bytes:
    out: list[int] = []
    for b in range(32):
        k1 = (b * 5 + 3) & 63
        k2 = (b * 11 + 19) & 63
        if k1 == k2:
            k2 = (k2 + 1) & 63
        for j in range(64):
            s1 = -13 if _parity6(k1 & j) else 13
            s2 = -7 if _parity6(k2 & j) else 7
            out.append(s1 + s2)
    return struct.pack(f"<{len(out)}h", *out)


def gen_gint_v_coherent_4k() -> bytes:
    # Exact V^dag({2*xr, 2*xi}, {0, 0}) / 4 so V produces sparse Z[i] mode
    out: list[int] = []
    for b in range(32):
        for m in range(16):
            xr = ((b + m) % 7) - 3
            xi = ((b * 3 + m) % 5) - 2
            ax, ay = 2 * xr, 2 * xi
            x_re = (ax + ay) >> 2
            x_im = (ay - ax) >> 2
            y_re = (ax - ay) >> 2
            y_im = (ax + ay) >> 2
            out.extend([x_re, x_im, y_re, y_im])
    return struct.pack(f"<{len(out)}h", *out)


def gen_time_sparse_4k() -> bytes:
    out = [0] * 2048
    for b in range(32):
        base = b * 64
        out[base + ((b * 7 + 1) & 63)] = 1000 + b
        out[base + ((b * 13 + 9) & 63)] = -750 - b
    return struct.pack(f"<{len(out)}h", *out)


def gen_walsh_m8_4k() -> bytes:
    out: list[int] = []
    for b in range(32):
        ks = [((p * 7 + b * 3 + 1) & 63) for p in range(8)]
        for j in range(64):
            acc = 0
            for idx, k in enumerate(ks):
                amp = (idx + 1) * 5
                acc += -amp if _parity6(k & j) else amp
            out.append(acc)
    return struct.pack(f"<{len(out)}h", *out)


def gen_prng_noise_4k() -> bytes:
    out: list[int] = []
    z = 0x9E3779B97F4A7C15
    mask64 = 0xFFFFFFFFFFFFFFFF
    for _ in range(2048):
        z = (z + 0x9E3779B97F4A7C15) & mask64
        x = z
        x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & mask64
        x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & mask64
        x ^= x >> 31
        u16 = x & 0xFFFF
        s16 = u16 - 65536 if u16 >= 32768 else u16
        out.append(s16)
    return struct.pack(f"<{len(out)}h", *out)


def main() -> int:
    assert INFO_BIN.is_file(), f"Missing {INFO_BIN}"
    assert DECOMP_BIN.is_file(), f"Missing {DECOMP_BIN}"

    corpora = [
        ("walsh_sparse_4k", gen_walsh_sparse_4k()),
        ("walsh_m8_4k", gen_walsh_m8_4k()),
        ("gint_v_coherent_4k", gen_gint_v_coherent_4k()),
        ("time_sparse_4k", gen_time_sparse_4k()),
        ("prng_noise_4k", gen_prng_noise_4k()),
    ]

    print("| Corpus | Raw (B) | INF1 (B) | ISP1 Dual-Basis (B) | ISP1+INF1 (B) | Blocks (T/W/G/R/Comb) | Roundtrip |")
    print("| --- | ---: | ---: | ---: | ---: | --- | --- |")

    with tempfile.TemporaryDirectory(prefix="info_superpos_bench_") as td:
        tdir = Path(td)
        for name, raw in corpora:
            raw_p = tdir / f"{name}.bin"
            inf_raw_p = tdir / f"{name}.inf"
            isp_p = tdir / f"{name}.isp1"
            isp_json_p = tdir / f"{name}.isp1.json"
            dec_p = tdir / f"{name}.dec"
            inf_isp_p = tdir / f"{name}.isp1.inf"

            raw_p.write_bytes(raw)
            subprocess.run([str(INFO_BIN), "compress", str(raw_p), str(inf_raw_p)], check=True, stdout=subprocess.DEVNULL)
            subprocess.run(
                [str(INFO_BIN), "dualbasis-encode", str(raw_p), str(isp_p), "--out-json", str(isp_json_p)],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            subprocess.run([str(INFO_BIN), "dualbasis-decode", str(isp_p), str(dec_p)], check=True, stdout=subprocess.DEVNULL)
            subprocess.run([str(INFO_BIN), "compress", str(isp_p), str(inf_isp_p)], check=True, stdout=subprocess.DEVNULL)

            assert hashlib.sha256(dec_p.read_bytes()).digest() == hashlib.sha256(raw).digest(), f"{name} roundtrip mismatch"
            st = json.loads(isp_json_p.read_text(encoding="utf-8"))
            inf_raw_sz = inf_raw_p.stat().st_size
            isp_sz = isp_p.stat().st_size
            isp_inf_sz = inf_isp_p.stat().st_size

            if name == "walsh_sparse_4k":
                assert isp_sz < inf_raw_sz and isp_sz < len(raw)
                assert st["blocks_walsh"] == 32
            elif name == "walsh_m8_4k":
                assert isp_sz < len(raw)
                assert st["blocks_walsh"] == 32 and st["blocks_comb"] == 32
            elif name == "gint_v_coherent_4k":
                assert isp_sz < len(raw) and st["gint_bytes"] < st["time_bytes"]
            elif name == "time_sparse_4k":
                assert isp_sz < len(raw) and st["blocks_time"] == 32
            elif name == "prng_noise_4k":
                assert isp_sz >= len(raw) and st["blocks_raw"] == 32

            blks = (
                f"{st['blocks_time']}/{st['blocks_walsh']}/{st['blocks_gint']}/"
                f"{st['blocks_raw']}/{st['blocks_comb']}"
            )
            print(
                f"| `{name}` | {len(raw)} | {inf_raw_sz} | {isp_sz} | {isp_inf_sz} | `{blks}` | SHA256-OK |"
            )

        # ISC1 Seeded FWHT-OMP Signed-Superposition Residual Codebook benchmark
        import math
        isc_in = tdir / "walsh_m8_4k.bin"
        isc_out = tdir / "walsh_m8_4k.isc1"
        isc_dec = tdir / "walsh_m8_4k.isc1.dec"
        isc_dec2 = tdir / "walsh_m8_4k.isc1.dec2"
        isc_js = tdir / "walsh_m8_4k.isc1.json"
        subprocess.run(
            [
                str(INFO_BIN), "codebook-encode", str(isc_in), str(isc_out),
                "--seed", "0x5EED15C1", "--stages", "4", "--log2-m", "3", "--out-json", str(isc_js),
            ],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        subprocess.run([str(INFO_BIN), "codebook-decode", str(isc_out), str(isc_dec)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([str(INFO_BIN), "codebook-decode", str(isc_out), str(isc_dec2)], check=True, stdout=subprocess.DEVNULL)
        assert isc_dec.read_bytes() == isc_dec2.read_bytes()
        cb_st = json.loads(isc_js.read_text(encoding="utf-8"))
        assert cb_st["energy_monotone_ok"] is True
        assert int(cb_st["resid_energy_l2"]) < int(cb_st["raw_energy_l2"])
        snr_db = 10.0 * math.log10(float(cb_st["raw_energy_l2"]) / max(1.0, float(cb_st["resid_energy_l2"])))
        red_pct = 100.0 * (1.0 - float(cb_st["resid_energy_l2"]) / float(cb_st["raw_energy_l2"]))
        print(
            f"\n[ISC1-BENCH] raw={cb_st['raw_bytes']}B -> isc1={cb_st['encoded_bytes']}B "
            f"({cb_st['raw_bytes'] / cb_st['encoded_bytes']:.2f}x) | energy_drop={red_pct:.2f}% "
            f"| SNR={snr_db:.2f} dB | mono={cb_st['energy_monotone_ok']} | det=OK"
        )

        aud_p = tdir / "superpos_audit.json"
        subprocess.run([str(INFO_BIN), "superpos-audit", "--out-json", str(aud_p)], check=True, stdout=subprocess.DEVNULL)
        aud = json.loads(aud_p.read_text(encoding="utf-8"))
        assert aud["ok"] is True and aud["sroute_exact_ok"] is True and aud["sroute_erasure_ok"] is True
        print(
            f"\n[SUPERPOS-BENCH] PASS | sframe=(proj={aud['sframe_ok']}, parseval={aud['sframe_parseval_ok']}, "
            f"1-slot-erase={aud['sframe_erasure_ok']}) | sroute=(exact={aud['sroute_exact_ok']}, "
            f"erase={aud['sroute_erasure_ok']}, hops={aud['sroute_hops']}) | AME(4,6)=(diag={aud['holo_diag_norm']}, "
            f"leak0={aud['holo_zero_leakage_shards']}/3, coh2of3={aud['holo_recover_2of3_shards']}/3, "
            f"rho2of3={aud['holo_recover_rho_shards']}/3)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
