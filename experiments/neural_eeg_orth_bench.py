#!/usr/bin/env python3
"""Benchmark NLL1, NSP1, ISP1 (dual-basis comb), and ISC1 (seeded FWHT-OMP)
on synthetic 1024ch neural spike-band & rhythmic EEG/ECoG waveforms using
INFO/build/bench_neural_codec.
"""

from __future__ import annotations

import argparse
import json
import math
import struct
import subprocess
import tempfile
from pathlib import Path
from typing import Dict, List


def clamp_i16(x: int) -> int:
    return max(-32768, min(32767, x))


def gen_neural_spike_lfp(n_samples: int = 20480) -> List[int]:
    """Low-amplitude smooth LFP baseline + sparse biphasic neural spikes."""
    out: List[int] = []
    seed = 0x9E3779B97F4A7C15
    for i in range(n_samples):
        seed = (seed * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        noise = ((seed >> 58) & 0x3F) - 32
        lfp = int(round(110.0 * math.sin(2.0 * math.pi * i / 128.0)))
        spike = 0
        pos = i % 256
        if pos == 19:
            spike = 1150
        elif pos == 20:
            spike = -1480
        elif pos == 21:
            spike = 620
        elif (i % 640) == 300:
            spike = -980
        out.append(clamp_i16(lfp + noise + spike))
    return out


def gen_eeg_spindle_alpha(n_samples: int = 20480) -> List[int]:
    """Slow cortical wave + rhythmic 10 Hz alpha / 14 Hz spindle bursts."""
    out: List[int] = []
    for i in range(n_samples):
        blk = (i // 64) & 7
        env = 1.0 if blk in (1, 2, 5) else 0.15
        slow = 360.0 * math.sin(2.0 * math.pi * i / 256.0)
        spindle = env * (680.0 * math.sin(2.0 * math.pi * (i % 64) / 16.0))
        out.append(clamp_i16(int(round(slow + spindle))))
    return out


def gen_ecog_dyadic_burst(n_samples: int = 20480) -> List[int]:
    """Block-sparse Walsh/dyadic cortical neural state transitions."""
    out: List[int] = []
    for i in range(n_samples):
        blk = i >> 6
        ph = i & 63
        w1 = 880 if (ph & 16) else -880
        w2 = 420 if (ph & 8) else -420
        w3 = 190 if ((ph & 4) ^ ((blk & 1) << 2)) else -190
        out.append(clamp_i16(w1 + w2 + w3))
    return out


def run_codec_bench(bench_bin: Path, samples: List[int]) -> Dict[str, object]:
    with tempfile.NamedTemporaryFile(suffix=".bin") as tmp:
        tmp.write(struct.pack(f"<{len(samples)}h", *samples))
        tmp.flush()
        proc = subprocess.run(
            [str(bench_bin), tmp.name, "64", "96"],
            check=True,
            capture_output=True,
            text=True,
        )
    return json.loads(proc.stdout.strip())


def main() -> int:
    parser = argparse.ArgumentParser(description="Benchmark INFO NLL1/NSP1/ISP1/ISC1 on neural/EEG waveforms")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    info_root = Path(__file__).resolve().parents[1]
    bench_bin = info_root / "build" / "bench_neural_codec"
    if not bench_bin.is_file():
        raise FileNotFoundError(f"Missing binary: {bench_bin} (run `make neural-codec-gpr`)")

    workloads = [
        ("neural_spike_1024ch", gen_neural_spike_lfp(20480)),
        ("eeg_spindle_alpha", gen_eeg_spindle_alpha(20480)),
        ("ecog_dyadic_burst", gen_ecog_dyadic_burst(20480)),
    ]

    results = []
    print("=== INFO Neural & EEG Orthogonal/Superposition Codec Benchmark (20,480 int16 = 40,960 B) ===")
    for name, samples in workloads:
        raw_bytes = len(samples) * 2
        res = run_codec_bench(bench_bin, samples)
        ll = res["lossless"]
        isp1 = res["isp1"]
        nsp_first = res["spike_rd"][0]
        isc_s2 = res["isc1"][0]
        isc_s4 = res["isc1"][1]

        assert ll["exact_roundtrip"] == 1, f"{name}: NLL1 failed exact roundtrip"
        assert isp1["exact_roundtrip"] == 1, f"{name}: ISP1 failed exact roundtrip"
        assert nsp_first["decode_ok"] == 1, f"{name}: NSP1 decode failed"
        assert isc_s2["decode_ok"] == 1 and isc_s2["energy_monotone_ok"] == 1, f"{name}: ISC1-s2 failed"
        assert isc_s4["decode_ok"] == 1 and isc_s4["energy_monotone_ok"] == 1, f"{name}: ISC1-s4 failed"

        print(
            f"[{name:20s}] "
            f"NLL1={ll['bytes']:5d}B ({raw_bytes/ll['bytes']:5.2f}x, {ll['frame_1024ch_1ms_ms']:.3f}ms) | "
            f"ISP1={isp1['bytes']:5d}B ({raw_bytes/isp1['bytes']:5.2f}x, comb={isp1['blocks_comb']:3d}, {isp1['frame_1024ch_1ms_ms']:.3f}ms) | "
            f"NSP1(q4=64)={nsp_first['bytes']:5d}B ({raw_bytes/nsp_first['bytes']:5.2f}x) | "
            f"ISC1(s2)={isc_s2['bytes']:5d}B ({raw_bytes/isc_s2['bytes']:5.2f}x, SNR={isc_s2['snr_db']:.1f}dB) | "
            f"ISC1(s4)={isc_s4['bytes']:5d}B ({raw_bytes/isc_s4['bytes']:5.2f}x, SNR={isc_s4['snr_db']:.1f}dB)"
        )
        results.append({"workload": name, "raw_bytes": raw_bytes, "metrics": res})

    if args.out_json is not None:
        args.out_json.write_text(json.dumps({"workloads": results}, indent=2) + "\n")
    print("NEURAL_EEG_ORTH_BENCH_PASS (3/3 workloads exact/monotone verified)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
