#!/usr/bin/env python3
"""Zero-Invasion Black-Box CoT MDL Compression & Early-Exit Benchmark (Time Rank-4).

Executes offline MPS inference on Qwen/Qwen2.5-0.5B-Instruct and
TinyLlama/TinyLlama-1.1B-Chat-v1.0 across a 30-item deterministic benchmark
(10 multi-step arithmetic, 10 syllogistic/transitive logic, 10 closed-world
constraint derivations), evaluates CoT information density vs. fluff with
Ring-0 `build/info`, evaluates two label-free causal early-exit policies
(`conservative` and `aggressive`) with 16-token `FINAL:` readout, and computes
paired permutation tests and 95% bootstrap confidence intervals.
"""

from __future__ import annotations

import argparse
import itertools
import json
import lzma
import math
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_INFO_BIN = ROOT / "build" / "info"
DEFAULT_OUT_JSON = Path(__file__).resolve().parent / "results_cot_mdl_mps.json"
DEFAULT_REPORT_MD = ROOT / "docs" / "COT_MDL_EARLY_EXIT_REPORT.md"

MODELS: List[str] = [
    "Qwen/Qwen2.5-0.5B-Instruct",
    "TinyLlama/TinyLlama-1.1B-Chat-v1.0",
]

SEED = 20261209
N_PERM = 2000
N_BOOT = 2000
R0_MAX_NEW_TOKENS = 24
R1_MAX_NEW_TOKENS = 220
R2_READOUT_MAX_NEW_TOKENS = 16

# Label-free causal stopping policies calibrated from information-theoretic
# density / Vitanyi NCD without inspecting gold labels.
POLICIES: Dict[str, Dict[str, Any]] = {
    "conservative": {
        "min_step": 2,
        "marginal_bpb_thresh": 2.00,
        "adj_ncd_thresh": 0.55,
        "consec_steps": 2,
        "single_step_bpb_floor": -1.0,
        "single_step_cond_info_floor": -1.0,
    },
    "aggressive": {
        "min_step": 2,
        "marginal_bpb_thresh": 2.80,
        "adj_ncd_thresh": 0.65,
        "consec_steps": 2,
        "single_step_bpb_floor": 1.50,
        "single_step_cond_info_floor": 2.20,
    },
}


def build_benchmark_items() -> List[Dict[str, str]]:
    """Return the 30-item deterministic verifiable problem-solving benchmark."""
    items: List[Dict[str, str]] = [
        # --- 10 Multi-step Arithmetic Word Problems (int) ---
        {
            "id": "arith_01",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "A bakery makes 18 muffins in the morning and 24 muffins in the afternoon. "
                "It sells 24 muffins during the day. How many muffins remain?"
            ),
            "gold": "18",
        },
        {
            "id": "arith_02",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "Maya saves $15 per week for 6 weeks. She then spends $28 on a jacket "
                "and splits the remaining money equally into 2 jars. How many dollars are in each jar?"
            ),
            "gold": "31",
        },
        {
            "id": "arith_03",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "A bus starts with 23 passengers. At the first stop, 7 people get off and "
                "12 people get on. At the second stop, half of the passengers get off. "
                "How many passengers remain on the bus?"
            ),
            "gold": "14",
        },
        {
            "id": "arith_04",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "Liam has 4 boxes with 9 pencils in each box. He gives 11 pencils to his sister "
                "and buys 7 more pencils. How many pencils does Liam have now?"
            ),
            "gold": "32",
        },
        {
            "id": "arith_05",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "A train travels at 60 miles per hour for 3 hours, then at 45 miles per hour "
                "for 2 hours. How many total miles does the train travel?"
            ),
            "gold": "270",
        },
        {
            "id": "arith_06",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "Elena buys 5 notebooks at $4 each and 3 pens at $2 each. "
                "She pays with a $50 bill. How many dollars in change does she receive?"
            ),
            "gold": "24",
        },
        {
            "id": "arith_07",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "A garden has 7 rows of 8 tomato plants. Each plant grows 5 tomatoes, "
                "and 35 tomatoes are eaten by birds. How many tomatoes are left?"
            ),
            "gold": "245",
        },
        {
            "id": "arith_08",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "Three friends share 48 stickers equally. One friend then gives away 5 stickers "
                "and finds 9 more stickers. How many stickers does that friend have now?"
            ),
            "gold": "20",
        },
        {
            "id": "arith_09",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "A tank holds 120 liters of water. A pump adds 15 liters per minute for 4 minutes, "
                "while a drain removes 8 liters per minute for 4 minutes. "
                "How many liters of water are in the tank after 4 minutes?"
            ),
            "gold": "148",
        },
        {
            "id": "arith_10",
            "category": "arithmetic",
            "answer_type": "int",
            "question": (
                "Sam reads 14 pages each day for 5 days. His book has 110 pages total. "
                "How many pages remain unread?"
            ),
            "gold": "40",
        },
        # --- 10 Transitive / Syllogistic Logic Deductions (yesno, 5 Yes / 5 No) ---
        {
            "id": "logic_01",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "All glints are blips. All blips are crons. All crons are drabs. "
                "Every zed is a glint. Is every zed a drab? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "logic_02",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "No metals in Box A are liquids at room temperature. All alloys in Box A are metals. "
                "Some objects in Box A are copper. Is any alloy in Box A a liquid at room temperature? "
                "Answer Yes or No."
            ),
            "gold": "No",
        },
        {
            "id": "logic_03",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "Alice is strictly taller than Bob. Bob is strictly taller than Carol. "
                "Carol is strictly taller than Dave. Is Alice strictly taller than Dave? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "logic_04",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "Alice is strictly taller than Bob. Bob is strictly taller than Carol. "
                "Carol is strictly taller than Dave. Is Dave strictly taller than Bob? Answer Yes or No."
            ),
            "gold": "No",
        },
        {
            "id": "logic_05",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "No reptiles have feathers. All vipers are reptiles. "
                "Is it true that no vipers have feathers? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "logic_06",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "All sparrows are birds. Some birds can swim. "
                "Does it logically follow from these two statements alone that some sparrows can swim? "
                "Answer Yes or No."
            ),
            "gold": "No",
        },
        {
            "id": "logic_07",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "If a server is offline, its status light is red. "
                "If a status light is red, an alert is logged. Server 7 is offline. "
                "Is an alert logged for Server 7? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "logic_08",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "If a file is encrypted, it requires a key. File X requires a key. "
                "Does it logically follow from these two statements alone that File X is encrypted? "
                "Answer Yes or No."
            ),
            "gold": "No",
        },
        {
            "id": "logic_09",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "Every member of Team A has a badge. Everyone with a badge has access to Lab 1. "
                "Everyone with access to Lab 1 has a locker. Priya is a member of Team A. "
                "Does Priya have a locker? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "logic_10",
            "category": "logic",
            "answer_type": "yesno",
            "question": (
                "No oak trees are evergreen. All pines are evergreen. Tree T is a pine. "
                "Can Tree T be an oak tree? Answer Yes or No."
            ),
            "gold": "No",
        },
        # --- 10 Closed-World Constraint Derivations (5 int + 5 yesno) ---
        {
            "id": "const_01",
            "category": "constraint",
            "answer_type": "int",
            "question": (
                "Three lockers numbered 1, 2, and 3 hold one color each: Red, Blue, or Green. "
                "Red is in locker 3. Blue is in a higher-numbered locker than Green. "
                "What is the locker number of Green?"
            ),
            "gold": "1",
        },
        {
            "id": "const_02",
            "category": "constraint",
            "answer_type": "yesno",
            "question": (
                "Four tasks A, B, C, D run in slots 1, 2, 3, and 4, one task per slot. "
                "C runs in slot 4. D runs immediately after B. A runs before B. "
                "Does A run in slot 1? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "const_03",
            "category": "constraint",
            "answer_type": "int",
            "question": (
                "Three books X, Y, Z sit on shelves 1, 2, and 3, one per shelf. "
                "X is not on shelf 1. Z is on shelf 3. Which shelf number holds book X?"
            ),
            "gold": "2",
        },
        {
            "id": "const_04",
            "category": "constraint",
            "answer_type": "yesno",
            "question": (
                "Three rooms 1, 2, and 3 each contain one pet: Cat, Dog, or Fish. "
                "The Cat is in room 1. The Fish is not in room 2. "
                "Is the Dog in room 3? Answer Yes or No."
            ),
            "gold": "No",
        },
        {
            "id": "const_05",
            "category": "constraint",
            "answer_type": "int",
            "question": (
                "Four runners P, Q, R, S finish in places 1, 2, 3, and 4 with no ties. "
                "P finishes directly ahead of Q. R finishes 1st. S finishes ahead of P. "
                "What place does Q finish?"
            ),
            "gold": "4",
        },
        {
            "id": "const_06",
            "category": "constraint",
            "answer_type": "yesno",
            "question": (
                "Three switches S1, S2, S3 are each ON or OFF. "
                "Exactly two switches are ON. S1 is OFF. Is S3 ON? Answer Yes or No."
            ),
            "gold": "Yes",
        },
        {
            "id": "const_07",
            "category": "constraint",
            "answer_type": "int",
            "question": (
                "Four crates labeled A, B, C, D weigh 10 kg, 20 kg, 30 kg, and 40 kg in some order. "
                "Crate C weighs 40 kg. Crate A is lighter than Crate B. Crate D weighs 10 kg. "
                "How many kilograms does Crate B weigh?"
            ),
            "gold": "30",
        },
        {
            "id": "const_08",
            "category": "constraint",
            "answer_type": "yesno",
            "question": (
                "Three students Amy, Ben, and Cal wear Red, Blue, or Green shirts, one color each. "
                "Amy does not wear Red or Blue. Ben does not wear Blue. "
                "Does Cal wear Green? Answer Yes or No."
            ),
            "gold": "No",
        },
        {
            "id": "const_09",
            "category": "constraint",
            "answer_type": "int",
            "question": (
                "Five houses numbered 1, 2, 3, 4, and 5 stand in a row. "
                "The Red house is number 1. The Blue house is number 3. "
                "The Green house is next to the Blue house, and the Yellow house is next to the Red house. "
                "What is the number of the White house?"
            ),
            "gold": "5",
        },
        {
            "id": "const_10",
            "category": "constraint",
            "answer_type": "yesno",
            "question": (
                "Four integers w, x, y, z are a permutation of {1, 2, 3, 4}. "
                "w + x = 3, w < x, and y > z. Is y equal to 4? Answer Yes or No."
            ),
            "gold": "Yes",
        },
    ]
    return items


def verify_benchmark_ground_truth(items: Sequence[Dict[str, str]]) -> None:
    """Programmatically verify arithmetic formulas and brute-force constraint uniqueness."""
    assert len(items) == 30, f"Expected 30 items, got {len(items)}"
    cats: Dict[str, int] = {}
    for it in items:
        cats[it["category"]] = cats.get(it["category"], 0) + 1
    assert cats == {"arithmetic": 10, "logic": 10, "constraint": 10}, f"Bad categories: {cats}"

    arith_gold = {
        "arith_01": str(18 + 24 - 24),
        "arith_02": str((15 * 6 - 28) // 2),
        "arith_03": str((23 - 7 + 12) // 2),
        "arith_04": str(4 * 9 - 11 + 7),
        "arith_05": str(60 * 3 + 45 * 2),
        "arith_06": str(50 - (5 * 4 + 3 * 2)),
        "arith_07": str(7 * 8 * 5 - 35),
        "arith_08": str(48 // 3 - 5 + 9),
        "arith_09": str(120 + (15 - 8) * 4),
        "arith_10": str(110 - 14 * 5),
    }

    # Brute-force constraint uniqueness checks
    sol_c1 = [
        p["Green"]
        for vals in itertools.permutations([1, 2, 3])
        for p in [dict(zip(["Red", "Blue", "Green"], vals))]
        if p["Red"] == 3 and p["Blue"] > p["Green"]
    ]
    sol_c2 = [
        "Yes" if p["A"] == 1 else "No"
        for vals in itertools.permutations([1, 2, 3, 4])
        for p in [dict(zip(["A", "B", "C", "D"], vals))]
        if p["C"] == 4 and p["D"] == p["B"] + 1 and p["A"] < p["B"]
    ]
    sol_c3 = [
        p["X"]
        for vals in itertools.permutations([1, 2, 3])
        for p in [dict(zip(["X", "Y", "Z"], vals))]
        if p["X"] != 1 and p["Z"] == 3
    ]
    sol_c4 = [
        "Yes" if p["Dog"] == 3 else "No"
        for vals in itertools.permutations([1, 2, 3])
        for p in [dict(zip(["Cat", "Dog", "Fish"], vals))]
        if p["Cat"] == 1 and p["Fish"] != 2
    ]
    sol_c5 = [
        p["Q"]
        for vals in itertools.permutations([1, 2, 3, 4])
        for p in [dict(zip(["P", "Q", "R", "S"], vals))]
        if p["Q"] == p["P"] + 1 and p["R"] == 1 and p["S"] < p["P"]
    ]
    sol_c6 = [
        "Yes" if s3 == 1 else "No"
        for s1, s2, s3 in itertools.product([0, 1], repeat=3)
        if s1 + s2 + s3 == 2 and s1 == 0
    ]
    sol_c7 = [
        p["B"]
        for vals in itertools.permutations([10, 20, 30, 40])
        for p in [dict(zip(["A", "B", "C", "D"], vals))]
        if p["C"] == 40 and p["A"] < p["B"] and p["D"] == 10
    ]
    sol_c8 = [
        "Yes" if p["Cal"] == "Green" else "No"
        for vals in itertools.permutations(["Red", "Blue", "Green"])
        for p in [dict(zip(["Amy", "Ben", "Cal"], vals))]
        if p["Amy"] not in ("Red", "Blue") and p["Ben"] != "Blue"
    ]
    sol_c9 = [
        p["White"]
        for vals in itertools.permutations([1, 2, 3, 4, 5])
        for p in [dict(zip(["Red", "Blue", "Green", "Yellow", "White"], vals))]
        if p["Red"] == 1
        and p["Blue"] == 3
        and abs(p["Green"] - p["Blue"]) == 1
        and abs(p["Yellow"] - p["Red"]) == 1
    ]
    sol_c10 = [
        "Yes" if y == 4 else "No"
        for w, x, y, z in itertools.permutations([1, 2, 3, 4])
        if w + x == 3 and w < x and y > z
    ]

    const_sols = {
        "const_01": sol_c1,
        "const_02": sol_c2,
        "const_03": sol_c3,
        "const_04": sol_c4,
        "const_05": sol_c5,
        "const_06": sol_c6,
        "const_07": sol_c7,
        "const_08": sol_c8,
        "const_09": sol_c9,
        "const_10": sol_c10,
    }

    for it in items:
        iid = it["id"]
        if iid in arith_gold:
            assert it["gold"] == arith_gold[iid], f"Mismatch on {iid}"
        if iid in const_sols:
            sols = const_sols[iid]
            assert len(sols) == 1, f"Constraint {iid} not unique: {sols}"
            assert str(sols[0]) == it["gold"], f"Mismatch on {iid}: {sols[0]} != {it['gold']}"


_FINAL_LINE_RE = re.compile(
    r"(?:^|\n)\s*(?:\*{0,2})FINAL(?:\s+ANSWER)?(?:\s*\*{0,2})\s*:\s*([^\n]+)",
    re.IGNORECASE,
)
_YESNO_RE = re.compile(r"\b(yes|no)\b", re.IGNORECASE)
_INT_RE = re.compile(r"-?\d+")


def _extract_value_from_span(span: str, answer_type: str) -> Optional[str]:
    clean = span.strip()
    if not clean or "<answer>" in clean.lower() or "<your answer>" in clean.lower():
        return None
    if answer_type == "yesno":
        matches = _YESNO_RE.findall(clean)
        if matches:
            return "Yes" if matches[-1].lower() == "yes" else "No"
        return None
    # int
    matches = _INT_RE.findall(clean.replace(",", ""))
    if matches:
        return str(int(matches[-1]))
    return None


def extract_answer(text: str, answer_type: str) -> Tuple[Optional[str], str]:
    """Deterministic zero-leakage answer extractor.

    Prioritizes explicit `FINAL:` / `Final Answer:` lines (taking the last valid
    match), and otherwise falls back to canonical last integer or last Yes/No.
    """
    final_matches = list(_FINAL_LINE_RE.finditer(text))
    for m in reversed(final_matches):
        val = _extract_value_from_span(m.group(1), answer_type)
        if val is not None:
            return val, "final_tag"

    val = _extract_value_from_span(text, answer_type)
    if val is not None:
        return val, "fallback_last"
    return None, "none"


def make_prompt(tokenizer: Any, question: str, regime: str, answer_type: str) -> str:
    """Format R0_Direct or R1_FullCoT prompt using the model's native chat template."""
    type_hint = "an integer" if answer_type == "int" else "Yes or No"
    if regime == "R0_Direct":
        user = (
            f"Question: {question}\n"
            f"Provide ONLY your final answer ({type_hint}) in the exact format:\n"
            f"FINAL: <answer>"
        )
    elif regime == "R1_FullCoT":
        user = (
            f"Question: {question}\n"
            f"Solve step by step using short numbered lines ('Step 1: ...', 'Step 2: ...') "
            f"and end with a single line 'FINAL: <answer>' where <answer> is {type_hint}."
        )
    else:
        raise ValueError(f"Unknown regime: {regime}")
    msgs = [{"role": "user", "content": user}]
    return str(tokenizer.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True))


def split_cot_steps(text: str) -> List[Dict[str, Any]]:
    """Causally split CoT text into steps with exact [start_char, end_char] spans."""
    if not text.strip():
        return []
    raw_lines: List[Tuple[int, int, str]] = []
    pos = 0
    for line in text.splitlines(keepends=True):
        stripped = line.strip()
        start = pos + (len(line) - len(line.lstrip()))
        end = pos + len(line.rstrip())
        if stripped:
            raw_lines.append((start, end, text[start:end]))
        pos += len(line)

    # Merge bare header lines like "### Step 1:" with the following line
    merged: List[Tuple[int, int, str]] = []
    header_only_re = re.compile(r"^(?:#+\s*)?(?:Step\s+\d+|Part\s+\d+)\s*:?\s*$", re.IGNORECASE)
    i = 0
    while i < len(raw_lines):
        s_i, e_i, txt_i = raw_lines[i]
        if header_only_re.match(txt_i) and i + 1 < len(raw_lines):
            _, e_n, _ = raw_lines[i + 1]
            merged.append((s_i, e_n, text[s_i:e_n]))
            i += 2
        else:
            merged.append((s_i, e_i, txt_i))
            i += 1

    # Split overly long single paragraphs (>180 chars) on sentence boundaries
    final_spans: List[Tuple[int, int, str]] = []
    sent_split_re = re.compile(r"(?<=[.!?])\s+")
    for s_i, e_i, txt_i in merged:
        if len(txt_i) <= 180 or _FINAL_LINE_RE.search("\n" + txt_i):
            final_spans.append((s_i, e_i, txt_i))
            continue
        last_rel = 0
        for m in sent_split_re.finditer(txt_i):
            if m.start() - last_rel >= 24:
                seg_s = s_i + last_rel
                seg_e = s_i + m.start()
                final_spans.append((seg_s, seg_e, text[seg_s:seg_e]))
                last_rel = m.end()
        if last_rel < len(txt_i):
            seg_s = s_i + last_rel
            final_spans.append((seg_s, e_i, text[seg_s:e_i]))

    steps: List[Dict[str, Any]] = []
    for idx, (s_c, e_c, seg) in enumerate(final_spans, start=1):
        has_final = bool(_FINAL_LINE_RE.search("\n" + seg))
        steps.append(
            {
                "step_idx": idx,
                "start_char": s_c,
                "end_char": e_c,
                "text": seg,
                "byte_len": len(seg.encode("utf-8")),
                "has_final_tag": has_final,
            }
        )
    return steps


class Ring0InfoClient:
    """Subprocess wrapper around Ring-0 `INFO/build/info` binary."""

    def __init__(self, info_bin: Path = DEFAULT_INFO_BIN) -> None:
        self.info_bin = Path(info_bin)
        if not self.info_bin.is_file():
            raise FileNotFoundError(f"Ring-0 info binary not found at {self.info_bin}")
        self._tmpdir = tempfile.TemporaryDirectory(prefix="info_cot_mdl_")
        self._tdir = Path(self._tmpdir.name)
        self._counter = 0

    def close(self) -> None:
        self._tmpdir.cleanup()

    def _next_prefix(self) -> str:
        self._counter += 1
        return f"c{self._counter:06d}"

    def eval_bpb(self, data: bytes, fast: bool = True) -> Dict[str, Any]:
        if not data:
            return {
                "orig_bytes": 0,
                "total_bits_q12": 0,
                "fast_mode": 1 if fast else 0,
                "alg_hits": 0,
                "match_hits": 0,
                "max_surprise_q12": 0,
                "spike_offset": 0,
                "bpb": 0.0,
            }
        tag = self._next_prefix()
        fin = self._tdir / f"{tag}_in.bin"
        fout = self._tdir / f"{tag}_eb.json"
        fin.write_bytes(data)
        cmd = [str(self.info_bin), "eval-bpb", str(fin)]
        if fast:
            cmd.append("--fast")
        cmd.extend(["--out-json", str(fout)])
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"eval-bpb failed ({res.returncode}): {res.stderr}")
        d = json.loads(fout.read_text(encoding="utf-8"))
        orig = max(1, int(d["orig_bytes"]))
        d["bpb"] = float(d["total_bits_q12"]) / (4096.0 * float(orig))
        return d

    def ncd(self, a_bytes: bytes, b_bytes: bytes) -> Dict[str, Any]:
        a_safe = a_bytes if a_bytes else b" "
        b_safe = b_bytes if b_bytes else b" "
        tag = self._next_prefix()
        fa = self._tdir / f"{tag}_a.bin"
        fb = self._tdir / f"{tag}_b.bin"
        fout = self._tdir / f"{tag}_ncd.json"
        fa.write_bytes(a_safe)
        fb.write_bytes(b_safe)
        res = subprocess.run(
            [str(self.info_bin), "ncd", str(fa), str(fb), "--out-json", str(fout)],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"ncd failed ({res.returncode}): {res.stderr}")
        d = json.loads(fout.read_text(encoding="utf-8"))
        la = int(d["la_bits_q12"])
        lb = int(d["lb_bits_q12"])
        lba = int(d["lb_given_a_bits_q12"])
        lab = int(d["la_given_b_bits_q12"])
        denom = max(1, max(la, lb))
        vitanyi_ncd = max(0.0, float(min(la + lba, lb + lab) - min(la, lb)) / float(denom))
        cond_b_given_a_bits = float(lba) / 4096.0
        cond_b_given_a_bpb = cond_b_given_a_bits / float(max(1, int(d["len_b"])))
        d["vitanyi_ncd"] = vitanyi_ncd
        d["cond_b_given_a_bits"] = cond_b_given_a_bits
        d["cond_b_given_a_bpb"] = cond_b_given_a_bpb
        return d

    def causal_mdl(self, x_bytes: bytes, y_bytes: bytes) -> Dict[str, Any]:
        """Run Ring-0 `causal-mdl` on space-padded equal-length X and Y byte streams."""
        x_safe = x_bytes if x_bytes else b" "
        y_safe = y_bytes if y_bytes else b" "
        n = max(len(x_safe), len(y_safe))
        xp = x_safe.ljust(n, b" ")
        yp = y_safe.ljust(n, b" ")
        tag = self._next_prefix()
        fx = self._tdir / f"{tag}_x.bin"
        fy = self._tdir / f"{tag}_y.bin"
        fout = self._tdir / f"{tag}_cm.json"
        fx.write_bytes(xp)
        fy.write_bytes(yp)
        res = subprocess.run(
            [str(self.info_bin), "causal-mdl", str(fx), str(fy), "--out-json", str(fout)],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"causal-mdl failed ({res.returncode}): {res.stderr}")
        d = json.loads(fout.read_text(encoding="utf-8"))
        d["causal_margin_bytes"] = int(d["rev_yx_bytes"]) - int(d["fwd_xy_bytes"])
        return d


def lzma_vitanyi_ncd(a_bytes: bytes, b_bytes: bytes) -> float:
    a_s = a_bytes if a_bytes else b" "
    b_s = b_bytes if b_bytes else b" "
    ca = len(lzma.compress(a_s))
    cb = len(lzma.compress(b_s))
    cab = len(lzma.compress(a_s + b"\n" + b_s))
    cba = len(lzma.compress(b_s + b"\n" + a_s))
    return max(0.0, float(min(cab, cba) - min(ca, cb)) / float(max(1, max(ca, cb))))


def map_steps_to_tokens(
    steps: List[Dict[str, Any]],
    cum_char_lens: List[int],
    total_tokens: int,
) -> None:
    """Attach exact generated token counts at each step boundary."""
    for st in steps:
        ec = int(st["end_char"])
        if not cum_char_lens:
            st["cum_tokens"] = 0
            continue
        tok_idx = len(cum_char_lens)
        for idx, clen in enumerate(cum_char_lens, start=1):
            if clen >= ec:
                tok_idx = idx
                break
        st["cum_tokens"] = min(total_tokens, tok_idx)
    prev_tok = 0
    for st in steps:
        st["step_tokens"] = max(0, int(st["cum_tokens"]) - prev_tok)
        prev_tok = int(st["cum_tokens"])


def analyze_cot_steps_and_mdl(
    info_client: Ring0InfoClient,
    question: str,
    gold: str,
    cot_text: str,
    steps: List[Dict[str, Any]],
    total_tokens: int,
) -> Dict[str, Any]:
    """Compute Ring-0 MDL metrics, causal streaming step deltas, and fluff fractions."""
    q_bytes = question.encode("utf-8")
    cot_bytes = cot_text.encode("utf-8")
    qcot_bytes = (question + "\n" + cot_text).encode("utf-8") if cot_text else q_bytes
    ans_bytes = f"FINAL: {gold}\n".encode("utf-8")

    eb_q = info_client.eval_bpb(q_bytes, fast=True)
    eb_cot = info_client.eval_bpb(cot_bytes, fast=True)
    eb_qcot = info_client.eval_bpb(qcot_bytes, fast=True)

    ncd_q_ans = info_client.ncd(q_bytes, ans_bytes)
    ncd_qcot_ans = info_client.ncd(qcot_bytes, ans_bytes)

    cm_q_ans = info_client.causal_mdl(q_bytes, ans_bytes)
    cm_qcot_ans = info_client.causal_mdl(qcot_bytes, ans_bytes)

    info_ans_mdl_delta_bits = (
        float(ncd_q_ans["cond_b_given_a_bits"]) - float(ncd_qcot_ans["cond_b_given_a_bits"])
    )
    causal_mdl_delta_bytes = (
        int(cm_qcot_ans["causal_margin_bytes"]) - int(cm_q_ans["causal_margin_bytes"])
    )

    # Strictly causal step-by-step streaming compression
    prev_prefix = question
    prev_lz_bytes = len(lzma.compress(prev_prefix.encode("utf-8")))
    first_final_step_idx: Optional[int] = None
    first_final_cum_tokens: Optional[int] = None

    step_records: List[Dict[str, Any]] = []
    for i, st in enumerate(steps):
        s_txt = st["text"]
        s_bytes = s_txt.encode("utf-8")
        cur_prefix = prev_prefix + "\n" + s_txt
        cur_lz_bytes = len(lzma.compress(cur_prefix.encode("utf-8")))
        delta_lz_bytes = cur_lz_bytes - prev_lz_bytes
        marginal_bpb = 8.0 * float(delta_lz_bytes) / float(max(1, len(s_bytes)))

        cond_info = info_client.ncd(prev_prefix.encode("utf-8"), s_bytes)
        cond_info_bpb = float(cond_info["cond_b_given_a_bpb"])

        if i > 0:
            prev_s_bytes = steps[i - 1]["text"].encode("utf-8")
            adj_info_ncd = float(info_client.ncd(prev_s_bytes, s_bytes)["vitanyi_ncd"])
            adj_lzma_ncd = float(lzma_vitanyi_ncd(prev_s_bytes, s_bytes))
        else:
            adj_info_ncd = 1.0
            adj_lzma_ncd = 1.0

        if st["has_final_tag"] and first_final_step_idx is None:
            first_final_step_idx = int(st["step_idx"])
            first_final_cum_tokens = int(st.get("cum_tokens", total_tokens))

        rec = {
            "step_idx": int(st["step_idx"]),
            "start_char": int(st["start_char"]),
            "end_char": int(st["end_char"]),
            "byte_len": int(st["byte_len"]),
            "step_tokens": int(st.get("step_tokens", 0)),
            "cum_tokens": int(st.get("cum_tokens", 0)),
            "has_final_tag": bool(st["has_final_tag"]),
            "delta_lzma_bytes": int(delta_lz_bytes),
            "marginal_bpb": marginal_bpb,
            "cond_info_bpb": cond_info_bpb,
            "adj_info_ncd": adj_info_ncd,
            "adj_lzma_ncd": adj_lzma_ncd,
            "text": s_txt,
        }
        step_records.append(rec)
        prev_prefix = cur_prefix
        prev_lz_bytes = cur_lz_bytes

    # Verifiable fluff metrics
    if total_tokens > 0 and first_final_cum_tokens is not None:
        post_final_tokens = max(0, total_tokens - first_final_cum_tokens)
        post_final_fluff_token_frac = float(post_final_tokens) / float(total_tokens)
    else:
        post_final_tokens = 0
        post_final_fluff_token_frac = 0.0

    cons_pol = POLICIES["conservative"]
    low_density_steps = [
        r
        for r in step_records
        if r["step_idx"] >= 2
        and (
            r["marginal_bpb"] < cons_pol["marginal_bpb_thresh"]
            or r["adj_info_ncd"] < cons_pol["adj_ncd_thresh"]
        )
    ]
    low_density_step_frac = (
        float(len(low_density_steps)) / float(len(step_records)) if step_records else 0.0
    )

    fluff_tokens = 0
    for r in step_records:
        is_post_final = (
            first_final_step_idx is not None and r["step_idx"] > first_final_step_idx
        )
        is_low_density = (
            r["step_idx"] >= 2
            and (
                r["marginal_bpb"] < cons_pol["marginal_bpb_thresh"]
                or r["adj_info_ncd"] < cons_pol["adj_ncd_thresh"]
            )
        )
        if is_post_final or is_low_density:
            fluff_tokens += int(r["step_tokens"])
    fluff_token_frac = (
        min(1.0, float(fluff_tokens) / float(total_tokens)) if total_tokens > 0 else 0.0
    )

    mean_marginal_bpb = (
        sum(r["marginal_bpb"] for r in step_records) / float(len(step_records))
        if step_records
        else 0.0
    )
    mean_adj_info_ncd = (
        sum(r["adj_info_ncd"] for r in step_records[1:]) / float(len(step_records) - 1)
        if len(step_records) > 1
        else 1.0
    )

    return {
        "cot_orig_bytes": int(eb_cot["orig_bytes"]),
        "cot_bpb": float(eb_cot["bpb"]),
        "cot_bits_q12": int(eb_cot["total_bits_q12"]),
        "cot_alg_hits": int(eb_cot["alg_hits"]),
        "cot_match_hits": int(eb_cot["match_hits"]),
        "q_bpb": float(eb_q["bpb"]),
        "qcot_bpb": float(eb_qcot["bpb"]),
        "ncd_q_ans_vitanyi": float(ncd_q_ans["vitanyi_ncd"]),
        "ncd_qcot_ans_vitanyi": float(ncd_qcot_ans["vitanyi_ncd"]),
        "q_to_ans_cond_bits": float(ncd_q_ans["cond_b_given_a_bits"]),
        "qcot_to_ans_cond_bits": float(ncd_qcot_ans["cond_b_given_a_bits"]),
        "info_ans_mdl_delta_bits": info_ans_mdl_delta_bits,
        "causal_mdl_q_ans_dir": str(cm_q_ans["predicted_dir"]),
        "causal_mdl_qcot_ans_dir": str(cm_qcot_ans["predicted_dir"]),
        "causal_mdl_q_ans_margin_bytes": int(cm_q_ans["causal_margin_bytes"]),
        "causal_mdl_qcot_ans_margin_bytes": int(cm_qcot_ans["causal_margin_bytes"]),
        "causal_mdl_delta_bytes": causal_mdl_delta_bytes,
        "num_steps": len(step_records),
        "first_final_step_idx": first_final_step_idx,
        "post_final_tokens": post_final_tokens,
        "post_final_fluff_token_frac": post_final_fluff_token_frac,
        "low_density_step_frac": low_density_step_frac,
        "fluff_token_frac": fluff_token_frac,
        "mean_marginal_bpb": mean_marginal_bpb,
        "mean_adj_info_ncd": mean_adj_info_ncd,
        "steps": step_records,
    }


def evaluate_causal_early_exit(
    step_records: List[Dict[str, Any]],
    policy_name: str,
) -> Dict[str, Any]:
    """Run strictly causal label-free early-exit monitor over step stream."""
    pol = POLICIES[policy_name]
    min_step = int(pol["min_step"])
    mbpb_th = float(pol["marginal_bpb_thresh"])
    ncd_th = float(pol["adj_ncd_thresh"])
    consec_req = int(pol["consec_steps"])
    floor_mbpb = float(pol["single_step_bpb_floor"])
    floor_cbpb = float(pol["single_step_cond_info_floor"])

    if not step_records:
        return {
            "policy": policy_name,
            "stop_step_idx": 0,
            "stop_reason": "empty",
            "needs_readout": True,
            "prefix_tokens": 0,
            "prefix_end_char": 0,
        }

    consec_low = 0
    for r in step_records:
        idx = int(r["step_idx"])
        if r["has_final_tag"]:
            return {
                "policy": policy_name,
                "stop_step_idx": idx,
                "stop_reason": "final_emitted",
                "needs_readout": False,
                "prefix_tokens": int(r["cum_tokens"]),
                "prefix_end_char": int(r["end_char"]),
            }
        if idx >= min_step:
            is_low = (float(r["marginal_bpb"]) < mbpb_th) or (float(r["adj_info_ncd"]) < ncd_th)
            consec_low = (consec_low + 1) if is_low else 0

            if (
                float(r["marginal_bpb"]) < floor_mbpb
                and float(r["cond_info_bpb"]) < floor_cbpb
            ):
                return {
                    "policy": policy_name,
                    "stop_step_idx": idx,
                    "stop_reason": "mdl_floor_collapse",
                    "needs_readout": True,
                    "prefix_tokens": int(r["cum_tokens"]),
                    "prefix_end_char": int(r["end_char"]),
                }
            if consec_low >= consec_req:
                reason = (
                    "redundancy_ncd"
                    if float(r["adj_info_ncd"]) < ncd_th and float(r["marginal_bpb"]) >= mbpb_th
                    else "mdl_consec_decay"
                )
                return {
                    "policy": policy_name,
                    "stop_step_idx": idx,
                    "stop_reason": reason,
                    "needs_readout": True,
                    "prefix_tokens": int(r["cum_tokens"]),
                    "prefix_end_char": int(r["end_char"]),
                }

    last = step_records[-1]
    return {
        "policy": policy_name,
        "stop_step_idx": int(last["step_idx"]),
        "stop_reason": "end_of_stream_no_final",
        "needs_readout": True,
        "prefix_tokens": int(last["cum_tokens"]),
        "prefix_end_char": int(last["end_char"]),
    }


def paired_permutation_test(
    x: Sequence[float],
    y: Sequence[float],
    n_perm: int = N_PERM,
    seed: int = SEED,
) -> Dict[str, Any]:
    """Two-sided exact/Monte-Carlo paired sign-flip permutation test on mean(x - y)."""
    assert len(x) == len(y) and len(x) > 0
    diffs = [float(a) - float(b) for a, b in zip(x, y)]
    n = len(diffs)
    obs = sum(diffs) / float(n)
    rng = random.Random(seed)
    ge_count = 0
    abs_obs = abs(obs)
    for _ in range(n_perm):
        s = 0.0
        for d in diffs:
            s += d if rng.random() < 0.5 else -d
        if abs(s / float(n)) >= abs_obs - 1e-12:
            ge_count += 1
    p_val = float(ge_count + 1) / float(n_perm + 1)

    # 95% paired bootstrap CI
    boot_means: List[float] = []
    for _ in range(N_BOOT):
        s = 0.0
        for _ in range(n):
            s += diffs[rng.randrange(n)]
        boot_means.append(s / float(n))
    boot_means.sort()
    ci_lo = boot_means[int(0.025 * (N_BOOT - 1))]
    ci_hi = boot_means[int(0.975 * (N_BOOT - 1))]
    return {
        "n": n,
        "mean_diff": obs,
        "ci95_low": ci_lo,
        "ci95_high": ci_hi,
        "p_value": p_val,
        "n_perm": n_perm,
        "n_boot": N_BOOT,
        "seed": seed,
    }


def two_sample_permutation_test(
    x: Sequence[float],
    y: Sequence[float],
    n_perm: int = N_PERM,
    seed: int = SEED,
) -> Optional[Dict[str, Any]]:
    """Two-sided unpaired permutation test + bootstrap 95% CI on mean(x) - mean(y)."""
    if len(x) == 0 or len(y) == 0:
        return None
    nx, ny = len(x), len(y)
    xf = [float(v) for v in x]
    yf = [float(v) for v in y]
    obs = (sum(xf) / float(nx)) - (sum(yf) / float(ny))
    pooled = xf + yf
    rng = random.Random(seed)
    ge_count = 0
    abs_obs = abs(obs)
    for _ in range(n_perm):
        perm = list(pooled)
        rng.shuffle(perm)
        mx = sum(perm[:nx]) / float(nx)
        my = sum(perm[nx:]) / float(ny)
        if abs(mx - my) >= abs_obs - 1e-12:
            ge_count += 1
    p_val = float(ge_count + 1) / float(n_perm + 1)

    boot_diffs: List[float] = []
    for _ in range(N_BOOT):
        mx = sum(xf[rng.randrange(nx)] for _ in range(nx)) / float(nx)
        my = sum(yf[rng.randrange(ny)] for _ in range(ny)) / float(ny)
        boot_diffs.append(mx - my)
    boot_diffs.sort()
    return {
        "n_x": nx,
        "n_y": ny,
        "mean_x": sum(xf) / float(nx),
        "mean_y": sum(yf) / float(ny),
        "mean_diff": obs,
        "ci95_low": boot_diffs[int(0.025 * (N_BOOT - 1))],
        "ci95_high": boot_diffs[int(0.975 * (N_BOOT - 1))],
        "p_value": p_val,
        "n_perm": n_perm,
        "n_boot": N_BOOT,
        "seed": seed,
    }


def bootstrap_ci_mean(vals: Sequence[float], n_boot: int = N_BOOT, seed: int = SEED) -> Dict[str, float]:
    n = len(vals)
    if n == 0:
        return {"mean": 0.0, "ci95_low": 0.0, "ci95_high": 0.0}
    vf = [float(v) for v in vals]
    rng = random.Random(seed)
    boots: List[float] = []
    for _ in range(n_boot):
        boots.append(sum(vf[rng.randrange(n)] for _ in range(n)) / float(n))
    boots.sort()
    return {
        "mean": sum(vf) / float(n),
        "ci95_low": boots[int(0.025 * (n_boot - 1))],
        "ci95_high": boots[int(0.975 * (n_boot - 1))],
    }


def compute_regime_metrics(
    records: Sequence[Dict[str, Any]],
    acc_key: str,
    tok_key: str,
    r1_mean_tokens: Optional[float] = None,
) -> Dict[str, Any]:
    n = len(records)
    accs = [1.0 if bool(r[acc_key]) else 0.0 for r in records]
    toks = [float(r[tok_key]) for r in records]
    n_correct = int(sum(accs))
    total_tokens = int(sum(toks))
    mean_tokens = float(total_tokens) / float(max(1, n))
    acc_ci = bootstrap_ci_mean(accs)
    tok_ci = bootstrap_ci_mean(toks)
    tokens_per_correct: Optional[float] = (
        float(total_tokens) / float(n_correct) if n_correct > 0 else None
    )
    savings_vs_r1_pct: Optional[float] = None
    if r1_mean_tokens is not None and r1_mean_tokens > 0.0:
        savings_vs_r1_pct = 100.0 * (r1_mean_tokens - mean_tokens) / r1_mean_tokens

    by_cat: Dict[str, Dict[str, Any]] = {}
    for cat in ("arithmetic", "logic", "constraint"):
        sub = [r for r in records if r["category"] == cat]
        sub_c = sum(1 for r in sub if bool(r[acc_key]))
        sub_t = sum(int(r[tok_key]) for r in sub)
        by_cat[cat] = {
            "n": len(sub),
            "correct": sub_c,
            "accuracy": float(sub_c) / float(max(1, len(sub))),
            "mean_tokens": float(sub_t) / float(max(1, len(sub))),
        }

    return {
        "n": n,
        "correct": n_correct,
        "accuracy": acc_ci["mean"],
        "accuracy_ci95": [acc_ci["ci95_low"], acc_ci["ci95_high"]],
        "total_tokens": total_tokens,
        "mean_tokens": tok_ci["mean"],
        "mean_tokens_ci95": [tok_ci["ci95_low"], tok_ci["ci95_high"]],
        "tokens_per_correct": tokens_per_correct,
        "token_savings_vs_r1_pct": savings_vs_r1_pct,
        "by_category": by_cat,
    }


def greedy_generate_mps(
    model: Any,
    tokenizer: Any,
    prompt_text: str,
    max_new_tokens: int,
    torch_mod: Any,
) -> Dict[str, Any]:
    """Run zero-invasion greedy black-box generation on MPS."""
    inputs = tokenizer(prompt_text, return_tensors="pt").to("mps")
    prompt_tokens = int(inputs["input_ids"].shape[1])
    t0 = time.perf_counter()
    with torch_mod.inference_mode():
        out = model.generate(
            **inputs,
            max_new_tokens=max_new_tokens,
            do_sample=False,
            use_cache=True,
            pad_token_id=tokenizer.eos_token_id,
        )
    if hasattr(torch_mod, "mps") and hasattr(torch_mod.mps, "synchronize"):
        torch_mod.mps.synchronize()
    dt = time.perf_counter() - t0
    gen_ids = out[0][prompt_tokens:].tolist()
    text = tokenizer.decode(gen_ids, skip_special_tokens=True)
    return {
        "prompt_tokens": prompt_tokens,
        "gen_tokens": len(gen_ids),
        "gen_ids": gen_ids,
        "text": text,
        "latency_s": dt,
    }


def run_mps_benchmark(
    info_bin: Path,
    out_json: Path,
    report_md: Path,
    limit: Optional[int] = None,
) -> Dict[str, Any]:
    """Execute full benchmark on MPS for both models and write JSON + Markdown report."""
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer

    if not torch.backends.mps.is_available():
        raise RuntimeError("MPS device is required for benchmark run but is not available.")

    items = build_benchmark_items()
    verify_benchmark_ground_truth(items)
    if limit is not None:
        items = items[:limit]

    info_client = Ring0InfoClient(info_bin=info_bin)
    try:
        model_results: Dict[str, Any] = {}
        t_all = time.perf_counter()

        for model_id in MODELS:
            print(f"[INFO-COT-MDL] Loading {model_id} offline on MPS...", flush=True)
            t_load = time.perf_counter()
            tokenizer = AutoTokenizer.from_pretrained(model_id, local_files_only=True)
            model = AutoModelForCausalLM.from_pretrained(
                model_id,
                local_files_only=True,
                dtype=torch.float16,
            ).to("mps")
            model.eval()
            load_s = time.perf_counter() - t_load
            print(f"[INFO-COT-MDL] Loaded {model_id} in {load_s:.2f}s", flush=True)

            item_records: List[Dict[str, Any]] = []
            readout_cache: Dict[Tuple[str, int], Dict[str, Any]] = {}

            for idx, it in enumerate(items, start=1):
                iid = it["id"]
                atype = it["answer_type"]
                gold = it["gold"]
                q = it["question"]

                # R0_Direct
                r0_prompt = make_prompt(tokenizer, q, "R0_Direct", atype)
                r0_gen = greedy_generate_mps(model, tokenizer, r0_prompt, R0_MAX_NEW_TOKENS, torch)
                r0_pred, r0_via = extract_answer(r0_gen["text"], atype)
                r0_correct = r0_pred == gold

                # R1_FullCoT
                r1_prompt = make_prompt(tokenizer, q, "R1_FullCoT", atype)
                r1_gen = greedy_generate_mps(model, tokenizer, r1_prompt, R1_MAX_NEW_TOKENS, torch)
                r1_pred, r1_via = extract_answer(r1_gen["text"], atype)
                r1_correct = r1_pred == gold

                # Exact token-to-char alignment for R1 prefix slicing
                cum_char_lens: List[int] = []
                gids = r1_gen["gen_ids"]
                for k_tok in range(1, len(gids) + 1):
                    cum_char_lens.append(
                        len(tokenizer.decode(gids[:k_tok], skip_special_tokens=True))
                    )

                steps = split_cot_steps(r1_gen["text"])
                map_steps_to_tokens(steps, cum_char_lens, r1_gen["gen_tokens"])
                mdl_info = analyze_cot_steps_and_mdl(
                    info_client, q, gold, r1_gen["text"], steps, r1_gen["gen_tokens"]
                )

                # R2_INFO_MDL_EarlyExit: conservative & aggressive
                r2_outcomes: Dict[str, Any] = {}
                for pol_name in ("conservative", "aggressive"):
                    dec = evaluate_causal_early_exit(mdl_info["steps"], pol_name)
                    stop_step = int(dec["stop_step_idx"])
                    end_char = int(dec["prefix_end_char"])
                    prefix_text = r1_gen["text"][:end_char]
                    prefix_tokens = int(dec["prefix_tokens"])

                    if dec["needs_readout"]:
                        ckey = (iid, stop_step)
                        if ckey not in readout_cache:
                            ro_prompt = r1_prompt + prefix_text.rstrip() + "\nFINAL:"
                            ro_gen = greedy_generate_mps(
                                model, tokenizer, ro_prompt, R2_READOUT_MAX_NEW_TOKENS, torch
                            )
                            readout_cache[ckey] = ro_gen
                        ro_gen = readout_cache[ckey]
                        ro_tokens = int(ro_gen["gen_tokens"])
                        ro_text = ro_gen["text"]
                        ro_lat = float(ro_gen["latency_s"])
                        combined = prefix_text.rstrip() + "\nFINAL:" + ro_text
                        pred, via = extract_answer("FINAL:" + ro_text, atype)
                        if pred is None:
                            pred, via = extract_answer(combined, atype)
                    else:
                        ro_tokens = 0
                        ro_text = ""
                        ro_lat = 0.0
                        pred, via = extract_answer(prefix_text, atype)

                    total_r2_tokens = prefix_tokens + ro_tokens
                    r2_outcomes[pol_name] = {
                        "stop_step_idx": stop_step,
                        "stop_reason": dec["stop_reason"],
                        "needs_readout": bool(dec["needs_readout"]),
                        "prefix_tokens": prefix_tokens,
                        "readout_tokens": ro_tokens,
                        "total_tokens": total_r2_tokens,
                        "readout_text": ro_text,
                        "readout_latency_s": ro_lat,
                        "pred": pred,
                        "extracted_via": via,
                        "correct": (pred == gold),
                    }

                rec = {
                    "id": iid,
                    "category": it["category"],
                    "answer_type": atype,
                    "gold": gold,
                    "question": q,
                    "r0_text": r0_gen["text"],
                    "r0_tokens": int(r0_gen["gen_tokens"]),
                    "r0_latency_s": float(r0_gen["latency_s"]),
                    "r0_pred": r0_pred,
                    "r0_via": r0_via,
                    "r0_correct": r0_correct,
                    "r1_text": r1_gen["text"],
                    "r1_tokens": int(r1_gen["gen_tokens"]),
                    "r1_latency_s": float(r1_gen["latency_s"]),
                    "r1_pred": r1_pred,
                    "r1_via": r1_via,
                    "r1_correct": r1_correct,
                    "mdl": mdl_info,
                    "r2_conservative": r2_outcomes["conservative"],
                    "r2_aggressive": r2_outcomes["aggressive"],
                    # Flattened fields for clean metric aggregation
                    "r2_cons_tokens": r2_outcomes["conservative"]["total_tokens"],
                    "r2_cons_correct": r2_outcomes["conservative"]["correct"],
                    "r2_aggr_tokens": r2_outcomes["aggressive"]["total_tokens"],
                    "r2_aggr_correct": r2_outcomes["aggressive"]["correct"],
                }
                item_records.append(rec)
                print(
                    f"[{model_id.split('/')[-1]} {idx:02d}/{len(items)} {iid}] "
                    f"R0={int(r0_correct)}({r0_gen['gen_tokens']}t) "
                    f"R1={int(r1_correct)}({r1_gen['gen_tokens']}t,bpb={mdl_info['cot_bpb']:.2f}) "
                    f"R2c={int(rec['r2_cons_correct'])}({rec['r2_cons_tokens']}t,{r2_outcomes['conservative']['stop_reason']}) "
                    f"R2a={int(rec['r2_aggr_correct'])}({rec['r2_aggr_tokens']}t,{r2_outcomes['aggressive']['stop_reason']})",
                    flush=True,
                )

            # Aggregate summary & statistical tests
            r0_summary = compute_regime_metrics(item_records, "r0_correct", "r0_tokens")
            r1_summary = compute_regime_metrics(item_records, "r1_correct", "r1_tokens")
            r2c_summary = compute_regime_metrics(
                item_records, "r2_cons_correct", "r2_cons_tokens", r1_summary["mean_tokens"]
            )
            r2a_summary = compute_regime_metrics(
                item_records, "r2_aggr_correct", "r2_aggr_tokens", r1_summary["mean_tokens"]
            )

            r0_acc_v = [1.0 if r["r0_correct"] else 0.0 for r in item_records]
            r1_acc_v = [1.0 if r["r1_correct"] else 0.0 for r in item_records]
            r2c_acc_v = [1.0 if r["r2_cons_correct"] else 0.0 for r in item_records]
            r2a_acc_v = [1.0 if r["r2_aggr_correct"] else 0.0 for r in item_records]

            r0_tok_v = [float(r["r0_tokens"]) for r in item_records]
            r1_tok_v = [float(r["r1_tokens"]) for r in item_records]
            r2c_tok_v = [float(r["r2_cons_tokens"]) for r in item_records]
            r2a_tok_v = [float(r["r2_aggr_tokens"]) for r in item_records]

            correct_bpbs = [float(r["mdl"]["cot_bpb"]) for r in item_records if r["r1_correct"]]
            wrong_bpbs = [float(r["mdl"]["cot_bpb"]) for r in item_records if not r["r1_correct"]]
            correct_deltas = [
                float(r["mdl"]["info_ans_mdl_delta_bits"]) for r in item_records if r["r1_correct"]
            ]
            wrong_deltas = [
                float(r["mdl"]["info_ans_mdl_delta_bits"])
                for r in item_records
                if not r["r1_correct"]
            ]
            correct_fluff = [
                float(r["mdl"]["fluff_token_frac"]) for r in item_records if r["r1_correct"]
            ]
            wrong_fluff = [
                float(r["mdl"]["fluff_token_frac"]) for r in item_records if not r["r1_correct"]
            ]

            fluff_summary = {
                "mean_cot_bpb": sum(float(r["mdl"]["cot_bpb"]) for r in item_records)
                / float(len(item_records)),
                "mean_q_bpb": sum(float(r["mdl"]["q_bpb"]) for r in item_records)
                / float(len(item_records)),
                "mean_qcot_bpb": sum(float(r["mdl"]["qcot_bpb"]) for r in item_records)
                / float(len(item_records)),
                "mean_info_ans_mdl_delta_bits": sum(
                    float(r["mdl"]["info_ans_mdl_delta_bits"]) for r in item_records
                )
                / float(len(item_records)),
                "mean_causal_mdl_delta_bytes": sum(
                    float(r["mdl"]["causal_mdl_delta_bytes"]) for r in item_records
                )
                / float(len(item_records)),
                "mean_post_final_fluff_token_frac": sum(
                    float(r["mdl"]["post_final_fluff_token_frac"]) for r in item_records
                )
                / float(len(item_records)),
                "mean_low_density_step_frac": sum(
                    float(r["mdl"]["low_density_step_frac"]) for r in item_records
                )
                / float(len(item_records)),
                "mean_fluff_token_frac": sum(
                    float(r["mdl"]["fluff_token_frac"]) for r in item_records
                )
                / float(len(item_records)),
                "correct_vs_wrong_cot_bpb": two_sample_permutation_test(correct_bpbs, wrong_bpbs),
                "correct_vs_wrong_ans_mdl_delta_bits": two_sample_permutation_test(
                    correct_deltas, wrong_deltas
                ),
                "correct_vs_wrong_fluff_frac": two_sample_permutation_test(
                    correct_fluff, wrong_fluff
                ),
            }

            tests = {
                "r1_vs_r0_accuracy": paired_permutation_test(r1_acc_v, r0_acc_v),
                "r1_vs_r0_tokens": paired_permutation_test(r1_tok_v, r0_tok_v),
                "r2_cons_vs_r1_accuracy": paired_permutation_test(r2c_acc_v, r1_acc_v),
                "r2_cons_vs_r1_tokens": paired_permutation_test(r2c_tok_v, r1_tok_v),
                "r2_aggr_vs_r1_accuracy": paired_permutation_test(r2a_acc_v, r1_acc_v),
                "r2_aggr_vs_r1_tokens": paired_permutation_test(r2a_tok_v, r1_tok_v),
                "r2_cons_vs_r0_accuracy": paired_permutation_test(r2c_acc_v, r0_acc_v),
                "r2_aggr_vs_r0_accuracy": paired_permutation_test(r2a_acc_v, r0_acc_v),
            }

            stop_reasons = {}
            for pol_key in ("r2_conservative", "r2_aggressive"):
                counts: Dict[str, int] = {}
                for r in item_records:
                    sr = str(r[pol_key]["stop_reason"])
                    counts[sr] = counts.get(sr, 0) + 1
                stop_reasons[pol_key] = counts

            model_results[model_id] = {
                "load_latency_s": load_s,
                "regimes": {
                    "R0_Direct": r0_summary,
                    "R1_FullCoT": r1_summary,
                    "R2_Conservative": r2c_summary,
                    "R2_Aggressive": r2a_summary,
                },
                "fluff_and_mdl_summary": fluff_summary,
                "stop_reason_counts": stop_reasons,
                "statistical_tests": tests,
                "items": item_records,
            }

            del model
            torch.mps.empty_cache()

        payload: Dict[str, Any] = {
            "meta": {
                "benchmark": "cot_mdl_early_exit",
                "time_rank": "Rank-4 (language processing x problem solving, P=0.5867, cas=0, pair_pz=0.00)",
                "seed": SEED,
                "n_perm": N_PERM,
                "n_boot": N_BOOT,
                "n_items": len(items),
                "models": MODELS,
                "policies": POLICIES,
                "r0_max_new_tokens": R0_MAX_NEW_TOKENS,
                "r1_max_new_tokens": R1_MAX_NEW_TOKENS,
                "r2_readout_max_new_tokens": R2_READOUT_MAX_NEW_TOKENS,
                "device": "mps",
                "dtype": "float16",
                "decoding": "greedy (do_sample=False, local_files_only=True)",
                "total_wall_s": time.perf_counter() - t_all,
            },
            "models": model_results,
        }
        assert_finite_json(payload)
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        render_markdown_report(payload, report_md)
        print(f"[INFO-COT-MDL] Wrote JSON: {out_json}", flush=True)
        print(f"[INFO-COT-MDL] Wrote Report: {report_md}", flush=True)
        return payload
    finally:
        info_client.close()


def assert_finite_json(obj: Any, path: str = "$") -> None:
    """Recursively verify zero NaN/Inf floats exist anywhere in payload."""
    if isinstance(obj, float):
        if math.isnan(obj) or math.isinf(obj):
            raise ValueError(f"Non-finite float at {path}: {obj}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_finite_json(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_finite_json(v, f"{path}[{i}]")


def _fmt_num(val: Optional[float], fmt: str = ".2f") -> str:
    if val is None:
        return "N/A"
    return format(val, fmt)


def _fmt_pct(val: float) -> str:
    return f"{100.0 * val:.1f}%"


def _fmt_ci(ci: List[float], scale: float = 1.0, fmt: str = ".1f", suffix: str = "") -> str:
    return f"[{ci[0] * scale:{fmt}}{suffix}, {ci[1] * scale:{fmt}}{suffix}]"


def render_markdown_report(payload: Dict[str, Any], out_md: Path) -> None:
    """Render concise, verifiable Markdown report from observed results JSON."""
    meta = payload["meta"]
    lines: List[str] = [
        "# Zero-Invasion Black-Box CoT MDL Compression & Early-Exit Benchmark",
        "",
        f"> **Track**: `Time` Rank-4 (`language processing × problem solving`, `P=0.5867`, `cas=0`, `pair_pz=0.00`)",
        f"> **Inference**: Zero-invasion offline black-box MPS (`{meta['dtype']}`, `{meta['decoding']}`), `N={meta['n_items']}` items (`10` arithmetic, `10` logic, `10` constraint)",
        f"> **Ring-0 MDL Engine**: `build/info` (`eval-bpb --fast`, `ncd`, `causal-mdl`) + causal step-wise `lzma` marginal bpb",
        f"> **Statistics**: Exact paired & two-sample permutation tests (`n_perm={meta['n_perm']}`, `seed={meta['seed']}`) + 95% bootstrap CIs (`n_boot={meta['n_boot']}`)",
        "",
        "## 1. Executive Summary & Unit Economics",
        "",
        "| Model | Regime | Acc (%) | 95% CI | Mean Tok | Savings vs R1 | Tok / Correct |",
        "|---|---|---:|---:|---:|---:|---:|",
    ]

    for model_id in meta["models"]:
        short = model_id.split("/")[-1]
        regs = payload["models"][model_id]["regimes"]
        for rname in ("R0_Direct", "R1_FullCoT", "R2_Conservative", "R2_Aggressive"):
            rm = regs[rname]
            sav = f"{rm['token_savings_vs_r1_pct']:+.1f}%" if rm["token_savings_vs_r1_pct"] is not None else "—"
            tpc = _fmt_num(rm["tokens_per_correct"], ".1f")
            lines.append(
                f"| `{short}` | `{rname}` | {_fmt_pct(rm['accuracy'])} ({rm['correct']}/{rm['n']}) | "
                f"{_fmt_ci(rm['accuracy_ci95'], 100.0, '.1f', '%')} | "
                f"{rm['mean_tokens']:.1f} | {sav} | {tpc} |"
            )

    lines.extend([
        "",
        "## 2. Category Breakdown (`arithmetic` / `logic` / `constraint`)",
        "",
        "| Model | Regime | Arithmetic | Logic | Constraint |",
        "|---|---|---:|---:|---:|",
    ])
    for model_id in meta["models"]:
        short = model_id.split("/")[-1]
        regs = payload["models"][model_id]["regimes"]
        for rname in ("R0_Direct", "R1_FullCoT", "R2_Conservative", "R2_Aggressive"):
            bc = regs[rname]["by_category"]
            a_s = f"{bc['arithmetic']['correct']}/{bc['arithmetic']['n']} ({bc['arithmetic']['mean_tokens']:.0f}t)"
            l_s = f"{bc['logic']['correct']}/{bc['logic']['n']} ({bc['logic']['mean_tokens']:.0f}t)"
            c_s = f"{bc['constraint']['correct']}/{bc['constraint']['n']} ({bc['constraint']['mean_tokens']:.0f}t)"
            lines.append(f"| `{short}` | `{rname}` | {a_s} | {l_s} | {c_s} |")

    lines.extend([
        "",
        "## 3. Ring-0 `INFO` CoT Information Density vs. Fluff",
        "",
        "| Model | Mean CoT `bpb` | `Q->Ans` -> `Q+CoT->Ans` Δbits | `causal-mdl` Δbytes | Post-FINAL Fluff % | Low-Density Step % | Total Fluff Tok % |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ])
    for model_id in meta["models"]:
        short = model_id.split("/")[-1]
        fl = payload["models"][model_id]["fluff_and_mdl_summary"]
        lines.append(
            f"| `{short}` | {fl['mean_cot_bpb']:.4f} | "
            f"{fl['mean_info_ans_mdl_delta_bits']:+.2f} | "
            f"{fl['mean_causal_mdl_delta_bytes']:+.2f} | "
            f"{100.0 * fl['mean_post_final_fluff_token_frac']:.1f}% | "
            f"{100.0 * fl['mean_low_density_step_frac']:.1f}% | "
            f"{100.0 * fl['mean_fluff_token_frac']:.1f}% |"
        )

    lines.extend(["", "### Correct vs. Wrong CoT `INFO` Compression Diagnostics", ""])
    for model_id in meta["models"]:
        short = model_id.split("/")[-1]
        fl = payload["models"][model_id]["fluff_and_mdl_summary"]
        lines.append(f"**`{short}`**:")
        for label, key in [
            ("CoT `bpb` (`Correct` vs `Wrong`)", "correct_vs_wrong_cot_bpb"),
            ("`Q->Ans` MDL Δbits (`Correct` vs `Wrong`)", "correct_vs_wrong_ans_mdl_delta_bits"),
            ("Fluff Token Fraction (`Correct` vs `Wrong`)", "correct_vs_wrong_fluff_frac"),
        ]:
            t = fl[key]
            if t is None:
                lines.append(f"- {label}: N/A (one group empty)")
            else:
                lines.append(
                    f"- {label}: Correct={t['mean_x']:.4f} (n={t['n_x']}), "
                    f"Wrong={t['mean_y']:.4f} (n={t['n_y']}), "
                    f"diff={t['mean_diff']:+.4f} "
                    f"[{t['ci95_low']:+.4f}, {t['ci95_high']:+.4f}], `p={t['p_value']:.4f}`"
                )
        lines.append("")

    lines.extend([
        "## 4. Paired Permutation Tests & Null/Negative Findings",
        "",
        "| Model | Comparison | Mean Diff | 95% Bootstrap CI | Exact Perm `p` | Direction / Note |",
        "|---|---|---:|---:|---:|---|",
    ])
    for model_id in meta["models"]:
        short = model_id.split("/")[-1]
        st = payload["models"][model_id]["statistical_tests"]
        for label, key, unit in [
            ("R1 vs R0 Accuracy", "r1_vs_r0_accuracy", "%"),
            ("R1 vs R0 Tokens", "r1_vs_r0_tokens", "t"),
            ("R2_Cons vs R1 Accuracy", "r2_cons_vs_r1_accuracy", "%"),
            ("R2_Cons vs R1 Tokens", "r2_cons_vs_r1_tokens", "t"),
            ("R2_Aggr vs R1 Accuracy", "r2_aggr_vs_r1_accuracy", "%"),
            ("R2_Aggr vs R1 Tokens", "r2_aggr_vs_r1_tokens", "t"),
        ]:
            t = st[key]
            scale = 100.0 if unit == "%" else 1.0
            diff_s = f"{t['mean_diff'] * scale:+.1f}{unit}"
            ci_s = f"[{t['ci95_low'] * scale:+.1f}{unit}, {t['ci95_high'] * scale:+.1f}{unit}]"
            sig = "p<0.05" if t["p_value"] < 0.05 else "null (p>=0.05)"
            lines.append(
                f"| `{short}` | {label} | {diff_s} | {ci_s} | `{t['p_value']:.4f}` | {sig} |"
            )

    lines.extend(["", "### R2 Early-Exit Stopping Triggers", ""])
    for model_id in meta["models"]:
        short = model_id.split("/")[-1]
        sr = payload["models"][model_id]["stop_reason_counts"]
        lines.append(f"- `{short}` Conservative: `{json.dumps(sr['r2_conservative'])}`")
        lines.append(f"- `{short}` Aggressive: `{json.dumps(sr['r2_aggressive'])}`")

    lines.extend([
        "",
        "## 5. Reproducibility",
        "",
        "```bash",
        "/usr/bin/python3 benchmarks/cot_mdl_early_exit/run_cot_mdl.py --selftest",
        "/usr/bin/python3 benchmarks/cot_mdl_early_exit/run_cot_mdl.py",
        "/usr/bin/python3 -m unittest tests/test_cot_mdl_early_exit.py -v",
        "```",
        "",
    ])
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_md.write_text("\n".join(lines), encoding="utf-8")


def run_selftest(info_bin: Path = DEFAULT_INFO_BIN) -> int:
    """Zero-GPU deterministic self-test verifying benchmark, Ring-0, early-exit, and stats."""
    # 1. Benchmark dataset & programmatic ground truth
    items = build_benchmark_items()
    verify_benchmark_ground_truth(items)

    # 2. Deterministic extractor tests (zero leakage, ignores placeholder)
    assert extract_answer("FINAL: 42\nWait, maybe 99?", "int") == ("42", "final_tag")
    assert extract_answer("Final Answer: Each jar contains $31.", "int") == ("31", "final_tag")
    assert extract_answer("FINAL: <answer>\nStep 1: 5+5=10\nFINAL: 10", "int") == ("10", "final_tag")
    assert extract_answer("Yes, every zed is a drab.", "yesno") == ("Yes", "fallback_last")
    assert extract_answer("Final: No", "yesno") == ("No", "final_tag")
    assert extract_answer("I cannot solve this.", "int") == (None, "none")

    # 3. Ring-0 INFO/build/info verification (eval-bpb, ncd, causal-mdl)
    client = Ring0InfoClient(info_bin=info_bin)
    try:
        q = (
            "All glints are blips. All blips are crons. All crons are drabs. "
            "Every zed is a glint. Is every zed a drab? Answer Yes or No."
        )
        productive_cot = (
            "Step 1: Every zed is a glint, and all glints are blips, so every zed is a blip.\n"
            "Step 2: All blips are crons and all crons are drabs, so every zed is a drab.\n"
            "FINAL: Yes\n"
            "Wait let me verify again: all glints are blips and all blips are crons."
        )
        repetitive_cot = (
            "Step 1: All glints are blips.\n"
            "- All glints are blips.\n"
            "- Blips are blips.\n"
            "- Blips are glints.\n"
            "- Glints are glints.\n"
            "- Glints are blips.\n"
            "- Blips are glints.\n"
            "- Glints are blips."
        )

        steps_prod = split_cot_steps(productive_cot)
        map_steps_to_tokens(
            steps_prod,
            [int(round(i * len(productive_cot) / 30.0)) for i in range(1, 31)],
            30,
        )
        mdl_prod = analyze_cot_steps_and_mdl(client, q, "Yes", productive_cot, steps_prod, 30)
        assert mdl_prod["cot_bpb"] > 0.0
        assert mdl_prod["post_final_fluff_token_frac"] > 0.0
        assert mdl_prod["first_final_step_idx"] == 3

        dec_prod_cons = evaluate_causal_early_exit(mdl_prod["steps"], "conservative")
        assert dec_prod_cons["stop_reason"] == "final_emitted"
        assert dec_prod_cons["stop_step_idx"] == 3
        assert not dec_prod_cons["needs_readout"]

        steps_rep = split_cot_steps(repetitive_cot)
        map_steps_to_tokens(
            steps_rep,
            [int(round(i * len(repetitive_cot) / 48.0)) for i in range(1, 49)],
            48,
        )
        mdl_rep = analyze_cot_steps_and_mdl(client, q, "Yes", repetitive_cot, steps_rep, 48)
        assert mdl_rep["cot_bpb"] < mdl_prod["cot_bpb"], (
            f"Expected repetitive CoT bpb ({mdl_rep['cot_bpb']}) < productive ({mdl_prod['cot_bpb']})"
        )
        dec_rep_cons = evaluate_causal_early_exit(mdl_rep["steps"], "conservative")
        dec_rep_aggr = evaluate_causal_early_exit(mdl_rep["steps"], "aggressive")
        assert dec_rep_cons["needs_readout"] and dec_rep_cons["stop_step_idx"] < len(steps_rep)
        assert dec_rep_aggr["needs_readout"] and dec_rep_aggr["stop_step_idx"] <= dec_rep_cons["stop_step_idx"]
    finally:
        client.close()

    # 4. Permutation test & bootstrap determinism
    p1 = paired_permutation_test([10, 12, 11, 14, 15, 13, 16, 12], [20, 22, 21, 24, 25, 23, 26, 22])
    p2 = paired_permutation_test([10, 12, 11, 14, 15, 13, 16, 12], [20, 22, 21, 24, 25, 23, 26, 22])
    assert p1 == p2, "Permutation test must be deterministic"
    assert abs(p1["mean_diff"] - (-10.0)) < 1e-9
    assert p1["p_value"] < 0.02

    ts = two_sample_permutation_test([1.5, 1.6, 1.4, 1.7], [4.1, 4.3, 4.2, 4.0])
    assert ts is not None and ts["p_value"] < 0.05

    assert_finite_json({"p1": p1, "ts": ts, "mdl_prod": mdl_prod, "mdl_rep": mdl_rep})
    print(
        f"[SELFTEST] PASS | 30 items verified | prod_bpb={mdl_prod['cot_bpb']:.3f} "
        f"rep_bpb={mdl_rep['cot_bpb']:.3f} | rep_early_stop=step {dec_rep_cons['stop_step_idx']}/{len(steps_rep)} "
        f"({dec_rep_cons['stop_reason']}) | perm_p={p1['p_value']:.4f}"
    )
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="CoT MDL Compression & Early-Exit Benchmark")
    parser.add_argument("--selftest", action="store_true", help="Run zero-GPU deterministic selftest")
    parser.add_argument("--info-bin", type=Path, default=DEFAULT_INFO_BIN, help="Path to build/info")
    parser.add_argument("--out-json", type=Path, default=DEFAULT_OUT_JSON, help="Output JSON path")
    parser.add_argument("--report-md", type=Path, default=DEFAULT_REPORT_MD, help="Output Markdown path")
    parser.add_argument("--limit", type=int, default=None, help="Optional limit on number of items")
    args = parser.parse_args(argv)

    if args.selftest:
        return run_selftest(info_bin=args.info_bin)

    run_mps_benchmark(
        info_bin=args.info_bin,
        out_json=args.out_json,
        report_md=args.report_md,
        limit=args.limit,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
