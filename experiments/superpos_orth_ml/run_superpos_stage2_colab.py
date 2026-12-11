#!/usr/bin/env python3
"""Colab T4 GPU Stage-2 Verification of META Superposition Orthogonal ML Theory.

Experiments (standalone, zero repo-external dependencies):
  Exp S1: Basis-Misalignment Stress Test (d=256, 8-class parity, aligned Walsh vs O(256) Haar rotation, 3 seeds)
  Exp S2: Real 60,000-Image FashionMNIST (d=1024 zero-padded 32x32, 10 classes)
  Exp S3: Real GPT-2 Attention KV-Cache Head Superposition (d=64, 144 heads: Scalar vs FWHT vs OMP)
"""

from __future__ import annotations

import json
import math
import time

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


def get_device() -> torch.device:
    if torch.cuda.is_available():
        return torch.device("cuda")
    if hasattr(torch.backends, "mps") and torch.backends.mps.is_available():
        return torch.device("mps")
    return torch.device("cpu")


def make_walsh_matrix(n: int, device: torch.device) -> torch.Tensor:
    idx = torch.arange(n, dtype=torch.int64, device=device)
    prod = idx[:, None] & idx[None, :]
    pop = torch.zeros((n, n), dtype=torch.int64, device=device)
    for b in range(int(math.log2(n))):
        pop = pop + ((prod >> b) & 1)
    return torch.where((pop & 1) == 0, 1.0, -1.0).to(torch.float32) / math.sqrt(float(n))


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


class ButterflyOrthLayer(nn.Module):
    """Exact log2(d)-stage vectorized 2x2 Givens butterfly orthogonal layer (O(d log d) params)."""

    def __init__(self, d: int):
        super().__init__()
        self.d = d
        self.stages = int(math.log2(d))
        assert (1 << self.stages) == d
        # Small random symmetry-breaking init near identity/Hadamard mix
        self.thetas = nn.Parameter(0.35 * torch.randn(self.stages, d // 2))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz = x.shape[:-1]
        cur = x
        for s in range(self.stages):
            m = 1 << s
            groups = self.d // (2 * m)
            xv = cur.reshape(*bsz, groups, 2, m)
            a = xv[..., 0, :]
            b = xv[..., 1, :]
            th = self.thetas[s].reshape(1, groups, m) if len(bsz) == 1 else self.thetas[s].reshape(groups, m)
            c = torch.cos(th)
            si = torch.sin(th)
            a_new = c * a - si * b
            b_new = si * a + c * b
            cur = torch.stack([a_new, b_new], dim=-2).reshape(*bsz, self.d)
        return cur


class PureLinearOrth(nn.Module):
    def __init__(self, d: int, n_cls: int):
        super().__init__()
        self.skew = nn.Parameter(0.02 * torch.randn(d, d))
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        W = torch.matrix_exp(0.5 * (self.skew - self.skew.T))
        return self.head(x @ W.T)


class DenseMLP(nn.Module):
    def __init__(self, d_in: int, h: int, n_cls: int):
        super().__init__()
        self.fc1 = nn.Linear(d_in, h)
        self.fc2 = nn.Linear(h, h)
        self.head = nn.Linear(h, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.head(F.relu(self.fc2(F.relu(self.fc1(x)))))


class ContinuousOrthMLP(nn.Module):
    def __init__(self, d: int, n_cls: int):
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


class FixedFWHTTopK(nn.Module):
    def __init__(self, h_mat: torch.Tensor, d: int, n_cls: int, k: int):
        super().__init__()
        self.register_buffer("h_mat", h_mat)
        self.k = k
        self.s1 = nn.Parameter(torch.ones(d))
        self.b1 = nn.Parameter(torch.zeros(d))
        self.s2 = nn.Parameter(torch.ones(d))
        self.b2 = nn.Parameter(torch.zeros(d))
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        h1 = TopKReLU.apply((x @ self.h_mat.T) * self.s1 + self.b1, self.k)
        h2 = TopKReLU.apply((h1 @ self.h_mat.T) * self.s2 + self.b2, self.k)
        return self.head(h2)


class ButterflySuperposTopK(nn.Module):
    """Exact Givens Butterfly orthogonal transforms + fixed FWHT residual + Top-k gating."""

    def __init__(self, h_mat: torch.Tensor, d: int, n_cls: int, k: int):
        super().__init__()
        self.register_buffer("h_mat", h_mat)
        self.k = k
        self.bf1 = ButterflyOrthLayer(d)
        self.s1 = nn.Parameter(torch.ones(d))
        self.b1 = nn.Parameter(torch.zeros(d))
        self.bf2 = ButterflyOrthLayer(d)
        self.s2 = nn.Parameter(torch.ones(d))
        self.b2 = nn.Parameter(torch.zeros(d))
        self.head = nn.Linear(d, n_cls)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        u1 = (self.bf1(x) @ self.h_mat.T) * self.s1 + self.b1
        h1 = TopKReLU.apply(u1, self.k)
        u2 = (self.bf2(h1) @ self.h_mat.T) * self.s2 + self.b2
        h2 = TopKReLU.apply(u2, self.k)
        return self.head(h2)


def n_params(m: nn.Module) -> int:
    return sum(p.numel() for p in m.parameters() if p.requires_grad)


def mdl_bits(m: nn.Module, d: int, k: int | None) -> int:
    return n_params(m) * 8 + ((2 * comb_bits_ceil(d, k)) if k is not None else 0)


def run_exp_s1(device: torch.device) -> dict:
    d = 256
    k_top = 32
    n_cls = 8
    h_mat = make_walsh_matrix(d, device)

    def gen_data(n: int, seed: int, q_rot: torch.Tensor | None) -> tuple[torch.Tensor, torch.Tensor]:
        rng = np.random.default_rng(seed)
        z = rng.normal(0.0, 0.08, size=(n, d)).astype(np.float32)
        b0 = rng.integers(0, 2, size=n)
        b1 = rng.integers(0, 2, size=n)
        s2 = rng.integers(0, 2, size=n)
        s3 = rng.integers(0, 2, size=n)
        b2 = s2 ^ s3
        z[:, 11] = np.where(b0 == 1, 1.5, -1.5)
        z[:, 47] = np.where(b1 == 1, 1.5, -1.5)
        z[:, 103] = np.where(s2 == 1, 1.5, -1.5)
        z[:, 199] = np.where(s3 == 1, 1.5, -1.5)
        y = (b0 * 4 + b1 * 2 + b2).astype(np.int64)
        z_t = torch.from_numpy(z).to(device)
        x_t = (z_t @ h_mat) + 0.04 * torch.randn((n, d), device=device)
        if q_rot is not None:
            x_t = x_t @ q_rot.T
        return x_t, torch.from_numpy(y).to(device)

    results = {}
    for regime in ("aligned_walsh", "rotated_O256"):
        regime_runs = {}
        for seed in (11, 22, 33):
            torch.manual_seed(seed)
            np.random.seed(seed)
            q_rot = None
            if regime == "rotated_O256":
                g = torch.Generator(device="cpu").manual_seed(1000 + seed)
                mat = torch.randn((d, d), generator=g)
                q_cpu, _ = torch.linalg.qr(mat)
                q_rot = q_cpu.to(device)
            x_tr, y_tr = gen_data(8192, seed * 10 + 1, q_rot)
            x_te, y_te = gen_data(2048, seed * 10 + 2, q_rot)

            specs = [
                ("PureLinearOrth_SO256", lambda: PureLinearOrth(d, n_cls), 70, 0.02, None),
                ("DenseMLP_256", lambda: DenseMLP(d, d, n_cls), 70, 0.008, None),
                ("ContinuousOrthMLP_SO256", lambda: ContinuousOrthMLP(d, n_cls), 70, 0.015, None),
                ("FixedFWHT_TopK_k32", lambda: FixedFWHTTopK(h_mat, d, n_cls, k_top), 70, 0.025, k_top),
                ("ButterflySuperpos_TopK_k32", lambda: ButterflySuperposTopK(h_mat, d, n_cls, k_top), 70, 0.025, k_top),
            ]
            for name, ctor, epochs, lr, sk in specs:
                t0 = time.time()
                mod = ctor().to(device)
                opt = torch.optim.Adam(mod.parameters(), lr=lr)
                bs = 1024
                for _ in range(epochs):
                    perm = torch.randperm(x_tr.shape[0], device=device)
                    for i in range(0, x_tr.shape[0], bs):
                        idx = perm[i : i + bs]
                        opt.zero_grad()
                        loss = F.cross_entropy(mod(x_tr[idx]), y_tr[idx])
                        loss.backward()
                        opt.step()
                with torch.no_grad():
                    acc = float((mod(x_te).argmax(dim=-1) == y_te).float().mean().item())
                dt = time.time() - t0
                mb = mdl_bits(mod, d, sk)
                regime_runs.setdefault(name, []).append({
                    "acc": acc,
                    "params": n_params(mod),
                    "mdl_bits": mb,
                    "eff": (acc * 100.0) / (mb / 1000.0),
                    "sec": dt,
                })

        agg = []
        for name, runs in regime_runs.items():
            accs = [r["acc"] for r in runs]
            effs = [r["eff"] for r in runs]
            agg.append({
                "model": name,
                "acc_mean": round(float(np.mean(accs)), 4),
                "acc_std": round(float(np.std(accs)), 4),
                "params": runs[0]["params"],
                "mdl_bits": runs[0]["mdl_bits"],
                "eff_pct_per_kbit": round(float(np.mean(effs)), 2),
                "sec_mean": round(float(np.mean([r["sec"] for r in runs])), 2),
            })
        results[regime] = agg
    return results


def run_exp_s2_fashionmnist(device: torch.device) -> list[dict]:
    import torchvision
    import torchvision.transforms as T

    tfm = T.Compose([T.Pad(2), T.ToTensor()])  # 28x28 -> 32x32 = 1024
    ds_tr = torchvision.datasets.FashionMNIST("/tmp/data", train=True, download=True, transform=tfm)
    ds_te = torchvision.datasets.FashionMNIST("/tmp/data", train=False, download=True, transform=tfm)

    x_tr = ds_tr.data.float().unsqueeze(1)
    x_tr = F.pad(x_tr, (2, 2, 2, 2)).reshape(-1, 1024) / 255.0
    x_tr = (x_tr - 0.25) * 2.0
    y_tr = ds_tr.targets.long()

    x_te = ds_te.data.float().unsqueeze(1)
    x_te = F.pad(x_te, (2, 2, 2, 2)).reshape(-1, 1024) / 255.0
    x_te = (x_te - 0.25) * 2.0
    y_te = ds_te.targets.long()

    x_tr, y_tr = x_tr.to(device), y_tr.to(device)
    x_te, y_te = x_te.to(device), y_te.to(device)

    d = 1024
    k_top = 128
    h_mat = make_walsh_matrix(d, device)

    class LinearRef(nn.Module):
        def __init__(self):
            super().__init__()
            self.fc = nn.Linear(d, 10)
        def forward(self, x):
            return self.fc(x)

    specs = [
        ("Linear_1024_10", LinearRef, 12, 0.005, None),
        ("DenseMLP_1024_512", lambda: DenseMLP(d, 512, 10), 12, 0.002, None),
        ("FixedFWHT_TopK_k128", lambda: FixedFWHTTopK(h_mat, d, 10, k_top), 12, 0.008, k_top),
        ("ButterflySuperpos_TopK_k128", lambda: ButterflySuperposTopK(h_mat, d, 10, k_top), 12, 0.008, k_top),
    ]

    out = []
    bs = 1024
    for name, ctor, epochs, lr, sk in specs:
        torch.manual_seed(42)
        t0 = time.time()
        mod = ctor().to(device)
        opt = torch.optim.Adam(mod.parameters(), lr=lr)
        for _ in range(epochs):
            perm = torch.randperm(x_tr.shape[0], device=device)
            for i in range(0, x_tr.shape[0], bs):
                idx = perm[i : i + bs]
                opt.zero_grad()
                loss = F.cross_entropy(mod(x_tr[idx]), y_tr[idx])
                loss.backward()
                opt.step()
        with torch.no_grad():
            acc = float((mod(x_te).argmax(dim=-1) == y_te).float().mean().item())
        dt = time.time() - t0
        mb = mdl_bits(mod, d, sk)
        out.append({
            "model": name,
            "test_acc": round(acc, 4),
            "params": n_params(mod),
            "mdl_bits": mb,
            "eff_pct_per_kbit": round((acc * 100.0) / (mb / 1000.0), 3),
            "sec": round(dt, 2),
        })
    return out


def topk_vec(x: torch.Tensor, k: int) -> torch.Tensor:
    _, idx = torch.topk(x.abs(), k=k, dim=-1)
    out = torch.zeros_like(x)
    return out.scatter(-1, idx, x.gather(-1, idx))


def omp_batch(y: torch.Tensor, dict_t: torch.Tensor, n_stages: int) -> torch.Tensor:
    """Deterministic seeded Rademacher+FWHT OMP equivalent to INFO ISC1 on shape (..., d)."""
    # dict_t: (M, d), unit-norm columns D = dict_t.T (d, M)
    orig_shape = y.shape
    d = orig_shape[-1]
    Y = y.reshape(-1, d).to(torch.float64)
    D = dict_t.to(torch.float64)  # (M, d)
    B = Y.shape[0]
    resid = Y.clone()
    recon = torch.zeros_like(Y)
    # Orthogonalize via sequential greedy pursuit + incremental Gram-Schmidt / exact ls on small K
    chosen = torch.zeros((B, n_stages), dtype=torch.long, device=Y.device)
    for st in range(n_stages):
        corr = torch.abs(resid @ D.T)
        if st > 0:
            corr.scatter_(1, chosen[:, :st], -1.0)
        best = torch.argmax(corr, dim=1)
        chosen[:, st] = best
        # Exact batch LS over selected atoms (tiny n_stages <= 16 -> ~ms on T4 GPU)
        atoms = D[chosen[:, : st + 1]]  # (B, s, d)
        G = torch.bmm(atoms, atoms.transpose(1, 2)) + 1e-9 * torch.eye(st + 1, device=Y.device, dtype=torch.float64)
        rhs = torch.bmm(atoms, Y.unsqueeze(-1))
        coeffs = torch.linalg.solve(G, rhs)  # (B, s, 1)
        recon = torch.bmm(coeffs.transpose(1, 2), atoms).squeeze(1)
        resid = Y - recon
    return recon.reshape(orig_shape).to(y.dtype)


def run_exp_s3_gpt2_kv(device: torch.device) -> dict:
    try:
        from transformers import AutoModelForCausalLM, AutoTokenizer
    except Exception as e:
        return {"skipped": True, "reason": f"transformers unavailable: {e}"}

    tok = AutoTokenizer.from_pretrained("gpt2")
    model = AutoModelForCausalLM.from_pretrained("gpt2").to(device).eval()

    text = (
        "Information-theoretic superposition encoding compresses dense residual neural trajectories "
        "using exact orthogonal Walsh-Hadamard transforms combined with combinatorial support ranking "
        "and deterministic dictionary pursuit. In fault-tolerant quantum architectures, Clifford gates "
        "preserve the discrete Wigner polytope while sparse non-Clifford phase shifts govern expressive power. "
    ) * 5
    enc = tok(text, return_tensors="pt", truncation=True, max_length=256).to(device)
    seq_len = enc["input_ids"].shape[1]

    d = 64
    h_mat = make_walsh_matrix(d, device)
    rng = np.random.default_rng(777)
    rad = torch.from_numpy((rng.choice([-1.0, 1.0], size=(128, d)) / math.sqrt(float(d))).astype(np.float32)).to(device)
    dict_256 = torch.cat([h_mat, rad], dim=0)  # (192, 64)

    q_all, k_all, v_all = [], [], []
    hooks = []

    def make_hook():
        def fn(mod, inp, out):
            x_in = inp[0]  # (1, T, 768)
            qkv = mod.c_attn(x_in)
            q, k, v = qkv.split(768, dim=-1)
            q_all.append(q.view(1, seq_len, 12, 64).permute(0, 2, 1, 3).squeeze(0).detach())
            k_all.append(k.view(1, seq_len, 12, 64).permute(0, 2, 1, 3).squeeze(0).detach())
            v_all.append(v.view(1, seq_len, 12, 64).permute(0, 2, 1, 3).squeeze(0).detach())
        return fn

    for blk in model.transformer.h:
        hooks.append(blk.attn.register_forward_hook(make_hook()))
    with torch.no_grad():
        _ = model(**enc)
    for hk in hooks:
        hk.remove()

    Q = torch.cat(q_all, dim=0)  # (144, T, 64)
    K = torch.cat(k_all, dim=0)
    V = torch.cat(v_all, dim=0)

    mask = torch.tril(torch.ones((seq_len, seq_len), device=device)).bool()
    scores_ref = (Q @ K.transpose(-1, -2)) / math.sqrt(float(d))
    scores_ref = scores_ref.masked_fill(~mask, -1e9)
    probs_ref = F.softmax(scores_ref, dim=-1)
    out_ref = probs_ref @ V

    def eval_pair(K_hat: torch.Tensor, V_hat: torch.Tensor) -> dict:
        k_snr = 10.0 * torch.log10(K.pow(2).sum() / (K - K_hat).pow(2).sum().clamp_min(1e-12))
        v_snr = 10.0 * torch.log10(V.pow(2).sum() / (V - V_hat).pow(2).sum().clamp_min(1e-12))
        sc = (Q @ K_hat.transpose(-1, -2)) / math.sqrt(float(d))
        sc = sc.masked_fill(~mask, -1e9)
        pr = F.softmax(sc, dim=-1)
        out_hat = pr @ V_hat
        cos = F.cosine_similarity(out_ref.reshape(-1, d), out_hat.reshape(-1, d), dim=-1).mean()
        kl = (probs_ref * (torch.log(probs_ref.clamp_min(1e-9)) - torch.log(pr.clamp_min(1e-9)))).sum(dim=-1).mean()
        return {
            "k_snr_db": round(float(k_snr.item()), 2),
            "v_snr_db": round(float(v_snr.item()), 2),
            "attn_out_cos": round(float(cos.item()), 5),
            "attn_kl": round(float(kl.item()), 5),
        }

    records = []
    for k_budget in (8, 16, 32):
        # 1. Scalar Top-k
        records.append({
            "method": "Scalar_TopK",
            "k_budget": k_budget,
            "compression_ratio_x": round(64.0 / k_budget, 2),
            **eval_pair(topk_vec(K, k_budget), topk_vec(V, k_budget)),
        })
        # 2. FWHT + Top-k (ISP1-style orthogonal sparse projection)
        Kh = topk_vec(K @ h_mat.T, k_budget) @ h_mat
        Vh = topk_vec(V @ h_mat.T, k_budget) @ h_mat
        records.append({
            "method": "FWHT_TopK",
            "k_budget": k_budget,
            "compression_ratio_x": round(64.0 / k_budget, 2),
            **eval_pair(Kh, Vh),
        })

    # 3. Seeded FWHT+Rademacher OMP (ISC1-style) for s=8, 16
    for s_st in (8, 16):
        Ko = omp_batch(K, dict_256, s_st)
        Vo = omp_batch(V, dict_256, s_st)
        records.append({
            "method": f"FWHT_OMP_ISC1_s{s_st}",
            "k_budget": s_st,
            "compression_ratio_x": round(64.0 / s_st, 2),
            **eval_pair(Ko, Vo),
        })

    return {"seq_len": seq_len, "heads_total": int(Q.shape[0]), "kv_results": records}


def main() -> int:
    t0 = time.time()
    dev = get_device()
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else str(dev)
    print(f"[COLAB-STAGE2] device={dev} name={gpu_name} torch={torch.__version__}", flush=True)

    s1 = run_exp_s1(dev)
    print("[EXP-S1] O(256) Basis-Misalignment Stress Test DONE", flush=True)

    s2 = run_exp_s2_fashionmnist(dev)
    print("[EXP-S2] Real FashionMNIST (60k train / 10k test) DONE", flush=True)

    s3 = run_exp_s3_gpt2_kv(dev)
    print("[EXP-S3] Real GPT-2 144-Head KV-Cache Superposition DONE", flush=True)

    doc = {
        "schema_version": "meta.superpos_stage2_colab.v1",
        "device": str(dev),
        "gpu_name": gpu_name,
        "torch_version": torch.__version__,
        "elapsed_sec": round(time.time() - t0, 2),
        "exp_s1_misaligned_o256": s1,
        "exp_s2_fashionmnist": s2,
        "exp_s3_gpt2_kv_cache": s3,
    }
    print("===COLAB_JSON_START===")
    print(json.dumps(doc, indent=2))
    print("===COLAB_JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
