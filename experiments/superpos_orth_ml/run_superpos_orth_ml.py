#!/usr/bin/env python3
"""Empirical Pareto & Superposition Capacity Benchmark for META x INFO x QUA.

Compares:
  1. PureLinearOrth (trainable SO(64) exp(A - A^T), linear — Clifford ceiling)
  2. DenseMLP (64 -> 64 -> 8 ReLU, dense O(d^2) trainable weights)
  3. ContinuousOrthMLP (trainable SO(64) exp(A - A^T) + ReLU)
  4. SuperposFWHT_TopK (k = 8, 16, 32: fixed exact FWHT + learned scales/biases + Top-k gating)

Also measures INFO/build/bench_neural_codec (NLL1/ISP1/ISC1) on real quantized layer
activations and contrasts exact Walsh orthogonal MoE buses against overcomplete
polysemantic superposition with iterative OMP interference cancellation.
"""

from __future__ import annotations

import json
import math
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


def make_walsh_matrix(n: int) -> torch.Tensor:
    idx = torch.arange(n, dtype=torch.int64)
    pop = torch.zeros((n, n), dtype=torch.int64)
    prod = idx[:, None] & idx[None, :]
    for b in range(int(math.log2(n))):
        pop = pop + ((prod >> b) & 1)
    h = torch.where((pop & 1) == 0, 1.0, -1.0) / math.sqrt(float(n))
    return h


def fwht_apply(x: torch.Tensor, h_mat: torch.Tensor) -> torch.Tensor:
    return x @ h_mat.T


def comb_bits_ceil(n: int, k: int) -> int:
    if k <= 0 or k >= n:
        return 0
    return math.ceil(math.log2(math.comb(n, k)))


class TopKReLU(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x: torch.Tensor, k: int) -> torch.Tensor:
        r = F.relu(x)
        if k >= x.shape[-1]:
            ctx.save_for_backward(torch.ones_like(x))
            return r
        _, idx = torch.topk(r.abs(), k=k, dim=-1)
        mask = torch.zeros_like(x)
        mask.scatter_(-1, idx, 1.0)
        ctx.save_for_backward(mask)
        return r * mask

    @staticmethod
    def backward(ctx, grad_out: torch.Tensor):
        (mask,) = ctx.saved_tensors
        return grad_out * mask, None


def make_spectral_parity_dataset(
    n_samples: int, d: int, seed: int, h_mat: torch.Tensor
) -> tuple[torch.Tensor, torch.Tensor]:
    rng = np.random.default_rng(seed)
    z = rng.normal(0.0, 0.10, size=(n_samples, d)).astype(np.float32)

    # 3 logical bits encoded into Walsh spectral modes + nonlinear cross-mode parity:
    # bit0 = sign(z[3]), bit1 = sign(z[11]), bit2 = sign(z[23]) XOR sign(z[31])
    b0 = rng.integers(0, 2, size=n_samples)
    b1 = rng.integers(0, 2, size=n_samples)
    s2 = rng.integers(0, 2, size=n_samples)
    s3 = rng.integers(0, 2, size=n_samples)
    b2 = s2 ^ s3

    z[:, 3] = np.where(b0 == 1, 1.35, -1.35)
    z[:, 11] = np.where(b1 == 1, 1.35, -1.35)
    z[:, 23] = np.where(s2 == 1, 1.35, -1.35)
    z[:, 31] = np.where(s3 == 1, 1.35, -1.35)

    # Add 2 random nuisance sparse Walsh modes to test Top-k selectivity
    for i in range(n_samples):
        m_a, m_b = rng.choice([5, 7, 13, 19, 29, 37, 43, 53], size=2, replace=False)
        z[i, m_a] = float(rng.choice([-0.8, 0.8]))
        z[i, m_b] = float(rng.choice([-0.8, 0.8]))

    y = (b0 * 4 + b1 * 2 + b2).astype(np.int64)
    z_t = torch.from_numpy(z)
    x_t = fwht_apply(z_t, h_mat) + 0.05 * torch.from_numpy(rng.normal(0.0, 1.0, size=(n_samples, d)).astype(np.float32))
    return x_t, torch.from_numpy(y)


class PureLinearOrth(nn.Module):
    def __init__(self, d: int = 64, n_cls: int = 8):
        super().__init__()
        self.skew = nn.Parameter(0.02 * torch.randn(d, d))
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        A = 0.5 * (self.skew - self.skew.T)
        W = torch.matrix_exp(A)
        return self.head(x @ W.T)


class DenseMLP(nn.Module):
    def __init__(self, d: int = 64, n_cls: int = 8):
        super().__init__()
        self.fc1 = nn.Linear(d, d)
        self.fc2 = nn.Linear(d, d)
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        h = F.relu(self.fc1(x))
        h = F.relu(self.fc2(h))
        return self.head(h)

    def hidden_activations(self, x: torch.Tensor) -> torch.Tensor:
        return F.relu(self.fc1(x))


class ContinuousOrthMLP(nn.Module):
    def __init__(self, d: int = 64, n_cls: int = 8):
        super().__init__()
        self.skew1 = nn.Parameter(0.05 * torch.randn(d, d))
        self.b1 = nn.Parameter(torch.zeros(d))
        self.skew2 = nn.Parameter(0.05 * torch.randn(d, d))
        self.b2 = nn.Parameter(torch.zeros(d))
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        W1 = torch.matrix_exp(0.5 * (self.skew1 - self.skew1.T))
        W2 = torch.matrix_exp(0.5 * (self.skew2 - self.skew2.T))
        h = F.relu(x @ W1.T + self.b1)
        h = F.relu(h @ W2.T + self.b2)
        return self.head(h)


class SuperposFWHTTopK(nn.Module):
    """Fixed exact FWHT orthogonal backbone + learned scales/biases + Top-k spectral gating."""

    def __init__(self, h_mat: torch.Tensor, d: int = 64, n_cls: int = 8, k: int = 16):
        super().__init__()
        self.register_buffer("h_mat", h_mat)
        self.k = k
        self.s1 = nn.Parameter(torch.ones(d))
        self.b1 = nn.Parameter(torch.zeros(d))
        self.s2 = nn.Parameter(torch.ones(d))
        self.b2 = nn.Parameter(torch.zeros(d))
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        u1 = fwht_apply(x, self.h_mat) * self.s1 + self.b1
        h1 = TopKReLU.apply(u1, self.k)
        u2 = fwht_apply(h1, self.h_mat) * self.s2 + self.b2
        h2 = TopKReLU.apply(u2, self.k)
        return self.head(h2)

    def hidden_activations(self, x: torch.Tensor) -> torch.Tensor:
        u1 = fwht_apply(x, self.h_mat) * self.s1 + self.b1
        return TopKReLU.apply(u1, self.k)


def param_count(m: nn.Module) -> int:
    return sum(p.numel() for p in m.parameters() if p.requires_grad)


def quantize_weight_mdl_bits(model: nn.Module, support_k: int | None, d: int = 64) -> dict:
    # Realistic post-training Q8/int8 weight bits + exact combinatorial Top-k support bits per layer
    n_p = param_count(model)
    weight_bits = n_p * 8
    support_bits = (2 * comb_bits_ceil(d, support_k)) if support_k is not None else 0
    total_bits = weight_bits + support_bits
    return {
        "params": n_p,
        "weight_bits_q8": weight_bits,
        "support_bits_comb": support_bits,
        "total_mdl_bits": total_bits,
    }


def train_and_eval(
    name: str,
    model: nn.Module,
    x_tr: torch.Tensor,
    y_tr: torch.Tensor,
    x_te: torch.Tensor,
    y_te: torch.Tensor,
    epochs: int,
    lr: float,
    support_k: int | None = None,
) -> dict:
    t0 = time.time()
    opt = torch.optim.Adam(model.parameters(), lr=lr)
    for _ in range(epochs):
        opt.zero_grad()
        logits = model(x_tr)
        loss = F.cross_entropy(logits, y_tr)
        loss.backward()
        opt.step()
    with torch.no_grad():
        pred = model(x_te).argmax(dim=-1)
        acc = float((pred == y_te).float().mean().item())
    dt = time.time() - t0
    mdl = quantize_weight_mdl_bits(model, support_k)
    acc_per_kbit = (acc * 100.0) / (mdl["total_mdl_bits"] / 1000.0)
    return {
        "model": name,
        "test_acc": round(acc, 4),
        "train_sec": round(dt, 3),
        **mdl,
        "acc_pct_per_kbit": round(acc_per_kbit, 2),
    }


def bench_channel_capacity(h_mat: torch.Tensor) -> dict:
    d = h_mat.shape[0]
    rng = np.random.default_rng(123)
    # 1. Exact orthogonal Walsh bus for K experts <= d
    orth_results = []
    for k_exp in (15, 32, 64):
        pay = torch.zeros(d)
        vals = torch.from_numpy(rng.uniform(-2.0, 2.0, size=k_exp).astype(np.float32))
        pay[:k_exp] = vals
        bus = h_mat @ pay
        rec = (h_mat.T @ bus)[:k_exp]
        rmse = float(torch.sqrt(torch.mean((rec - vals) ** 2)).item())
        orth_results.append({"experts": k_exp, "dim": d, "rmse": rmse, "crosstalk_max": float((rec - vals).abs().max().item())})

    # 2. Overcomplete polysemantic frame (M features > d=64, sparse s active)
    poly_results = []
    for m_feat in (96, 128, 192):
        # Normalized Rademacher quasi-orthogonal frame
        dict_raw = rng.choice([-1.0, 1.0], size=(d, m_feat)).astype(np.float64) / math.sqrt(float(d))
        for s_act in (2, 4, 8):
            naive_sq, omp_sq, sig_sq = 0.0, 0.0, 0.0
            trials = 40
            for _ in range(trials):
                idx = rng.choice(m_feat, size=s_act, replace=False)
                x = np.zeros(m_feat, dtype=np.float64)
                x[idx] = rng.choice([-1.0, 1.0], size=s_act) * rng.uniform(0.7, 1.3, size=s_act)
                y = dict_raw @ x
                # Naive linear matched filter (polysemantic interference limit)
                x_naive = dict_raw.T @ y
                naive_sq += float(np.sum((x_naive - x) ** 2))
                sig_sq += float(np.sum(x ** 2))

                # Orthogonal Matching Pursuit (same philosophy as INFO ISC1 codebook)
                resid = y.copy()
                supp = []
                for _step in range(s_act):
                    corr = np.abs(dict_raw.T @ resid)
                    if supp:
                        corr[supp] = -1.0
                    j = int(np.argmax(corr))
                    supp.append(j)
                    A_s = dict_raw[:, supp]
                    c_s, *_ = np.linalg.lstsq(A_s, y, rcond=None)
                    resid = y - A_s @ c_s
                x_omp = np.zeros(m_feat, dtype=np.float64)
                x_omp[supp] = c_s
                omp_sq += float(np.sum((x_omp - x) ** 2))

            naive_snr = 10.0 * math.log10(sig_sq / max(naive_sq, 1e-18))
            omp_snr = 10.0 * math.log10(sig_sq / max(omp_sq, 1e-18))
            poly_results.append({
                "features_m": m_feat,
                "dim": d,
                "sparsity_s": s_act,
                "naive_snr_db": round(naive_snr, 2),
                "omp_snr_db": round(omp_snr, 2),
                "omp_gain_db": round(omp_snr - naive_snr, 2),
            })

    return {"orthogonal_walsh_bus": orth_results, "overcomplete_polysemantic": poly_results}


def bench_info_wire_on_activations(dense_act: torch.Tensor, sup_act: torch.Tensor) -> dict:
    info_root = Path(__file__).resolve().parents[2]
    bench_bin = info_root / "build" / "bench_neural_codec"
    if not bench_bin.is_file():
        return {"skipped": True, "reason": "INFO/build/bench_neural_codec not built"}

    out = {}
    for label, tensor in (("DenseMLP_act", dense_act), ("SuperposFWHT_k16_act", sup_act)):
        # Take first 128 samples x 64 dims = 8192 int16 values = 16384 B
        flat = torch.clamp(torch.round(tensor[:128].reshape(-1) * 512.0), -32000, 32000).to(torch.int16).cpu().numpy()
        with tempfile.NamedTemporaryFile(suffix=".bin") as f:
            f.write(flat.tobytes())
            f.flush()
            proc = subprocess.run([str(bench_bin), f.name, "64"], check=True, capture_output=True, text=True)
        doc = json.loads(proc.stdout.strip())
        raw_b = len(flat) * 2
        out[label] = {
            "raw_bytes": raw_b,
            "nll1_bytes": doc["lossless"]["bytes"],
            "nll1_ratio": round(raw_b / doc["lossless"]["bytes"], 2),
            "isp1_bytes": doc["isp1"]["bytes"],
            "isp1_ratio": round(raw_b / doc["isp1"]["bytes"], 2),
            "isp1_exact": doc["isp1"]["exact_roundtrip"] == 1,
            "isc1_s2_bytes": doc["isc1"][0]["bytes"],
            "isc1_s2_snr_db": doc["isc1"][0]["snr_db"],
        }
    return out


def main() -> int:
    torch.manual_seed(42)
    np.random.seed(42)

    d = 64
    h_mat = make_walsh_matrix(d)
    x_tr, y_tr = make_spectral_parity_dataset(1024, d, seed=42, h_mat=h_mat)
    x_te, y_te = make_spectral_parity_dataset(512, d, seed=99, h_mat=h_mat)

    models = [
        ("PureLinearOrth_Clifford", PureLinearOrth(d), 150, 0.04, None),
        ("DenseMLP_ReLU", DenseMLP(d), 150, 0.015, None),
        ("ContinuousOrthMLP_SO64", ContinuousOrthMLP(d), 150, 0.03, None),
        ("SuperposFWHT_TopK_k8", SuperposFWHTTopK(h_mat, d, k=8), 150, 0.03, 8),
        ("SuperposFWHT_TopK_k16", SuperposFWHTTopK(h_mat, d, k=16), 150, 0.03, 16),
        ("SuperposFWHT_TopK_k32", SuperposFWHTTopK(h_mat, d, k=32), 150, 0.03, 32),
    ]

    pareto = []
    trained_objs = {}
    print("=== Task 1: Spectral + Nonlinear Parity (d=64, 8-class) Pareto Frontier ===")
    for name, mod, ep, lr, sk in models:
        res = train_and_eval(name, mod, x_tr, y_tr, x_te, y_te, ep, lr, sk)
        pareto.append(res)
        trained_objs[name] = mod
        print(
            f"  [{name:25s}] acc={res['test_acc']*100:5.1f}% | "
            f"params={res['params']:5d} | mdl={res['total_mdl_bits']:6d}b "
            f"(supp={res['support_bits_comb']:3d}b) | eff={res['acc_pct_per_kbit']:6.2f}%/kb | {res['train_sec']:.2f}s"
        )

    assert pareto[0]["test_acc"] < 0.65, f"Linear Clifford unexpected accuracy: {pareto[0]}"
    assert pareto[4]["test_acc"] > 0.90, f"SuperposFWHT k=16 underperformed: {pareto[4]}"
    assert pareto[4]["acc_pct_per_kbit"] > pareto[1]["acc_pct_per_kbit"], "SuperposFWHT should lead MDL efficiency"

    cap = bench_channel_capacity(h_mat)
    print("\n=== Task 2: Orthogonal MoE Bus vs Polysemantic Superposition Capacity (d=64) ===")
    for r in cap["orthogonal_walsh_bus"]:
        print(f"  [Walsh Orth Bus K={r['experts']:2d}/64] rmse={r['rmse']:.2e} max_xtalk={r['crosstalk_max']:.2e}")
        assert r["crosstalk_max"] < 1e-5
    for r in cap["overcomplete_polysemantic"]:
        print(
            f"  [Polysemantic M={r['features_m']:3d} s={r['sparsity_s']}] "
            f"naive_SNR={r['naive_snr_db']:5.2f}dB -> OMP_SNR={r['omp_snr_db']:6.2f}dB "
            f"(gain=+{r['omp_gain_db']:.2f}dB)"
        )
        assert r["omp_gain_db"] > 5.0

    with torch.no_grad():
        dense_act = trained_objs["DenseMLP_ReLU"].hidden_activations(x_te)
        sup_act = trained_objs["SuperposFWHT_TopK_k16"].hidden_activations(x_te)
    wire = bench_info_wire_on_activations(dense_act, sup_act)
    print("\n=== Task 3: INFO Wire Codec on Real Trained Layer Activations (16,384 B raw) ===")
    for k, v in wire.items():
        if isinstance(v, dict) and "nll1_bytes" in v:
            print(
                f"  [{k:21s}] NLL1={v['nll1_bytes']:5d}B ({v['nll1_ratio']}x) | "
                f"ISP1={v['isp1_bytes']:5d}B ({v['isp1_ratio']}x exact={v['isp1_exact']}) | "
                f"ISC1(s2)={v['isc1_s2_bytes']:5d}B (SNR={v['isc1_s2_snr_db']}dB)"
            )

    summary = {
        "schema_version": "meta.superpos_orth_ml.v1",
        "task1_pareto": pareto,
        "task2_capacity": cap,
        "task3_activation_wire": wire,
    }
    out_path = Path(__file__).resolve().parent / "results_superpos_orth_ml.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print("\nSUPERPOS_ORTH_ML_BENCH_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
