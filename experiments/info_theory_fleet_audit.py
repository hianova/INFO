#!/usr/bin/env python3
"""Physical-Cost Levin Kt & Lossless Law-MDL Fleet Audit.

Audits:
- Suite A: `Discover` (`universal --world all` with canonical packed binary
  hypothesis cost + `dump-streams` quotient compressibility).
- Suite B: All 12 `nature` theoretical repositories (`PHY`, `CHEM`, `QUA`,
  `MATH`, `ELE`, `ECON`, `SOUND`, `CELL`, `ORBIT`, `GRID`, `ROBO`, `INFO`)
  via a genuinely lossless, bit-exact reversible canonical schema + columnar
  value decomposition (`decode_domain_artifact(law_spec, residual) == raw_data`
  verified by SHA-256 on 12/12 domains), plus anti-gerrymandering memorized
  lookup rejection (`12/12`).
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
from typing import Any

INFO_ROOT = Path(__file__).resolve().parents[1]
NATURE_ROOT = INFO_ROOT.parent
DISCOVER_DIR = NATURE_ROOT / "Discover"
DISCOVER_BIN = DISCOVER_DIR / "build" / "discover"

if str(INFO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(INFO_ROOT / "tools"))

from info_physical_kt import _gen_lfsr23, eval_kt, eval_law_mdl  # noqa: E402

# Binary codec tags
MAGIC_LSCH = b"LSCH4"
MAGIC_LFSR = b"LFSR"
MAGIC_BINH = b"BINH"

_HDR_LFSR = struct.Struct("<4sII")
_HDR_BINH = struct.Struct("<4s4sI")
_TRAILER_LSCH = struct.Struct("<II")

_DISC_QUAD = struct.Struct("<BHHf")
_DISC_LOG = struct.Struct("<BHH")
_DISC_PERIOD = struct.Struct("<BHHBf")
_DISC_QUOT = struct.Struct("<4sf")

# Structural opcodes for LSCH4
_OP_LIT_SINGLETON = 0x00
_OP_LIT_COL = 0x01
_OP_OBJ_TMPL = 0x02
_OP_OBJ_CUSTOM = 0x03
_OP_ARR_EMPTY = 0x04
_OP_ARR_TMPL = 0x05
_OP_ARR_UNIFORM_LIT = 0x06
_OP_ARR_UNIFORM_TUP = 0x07
_OP_ARR_GENERAL = 0x08
_OP_OBJ_EMPTY = 0x09
_OP_ARR_FLAT_TMPL = 0x0A

# Column encodings
_COL_UTF8 = 0
_COL_F64_BP = 1
_COL_STR_UNQUOTED = 2

# Formatting modes
_FMT_COMPACT = 0
_FMT_INDENT2_NL = 1
_FMT_CUSTOM_WS = 2

_JSON_TOKEN_RE = re.compile(
    rb"""\s+|"(?:\\.|[^"\\])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null|[{}\[\]:,]"""
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _read_bytes(path: Path) -> bytes:
    with path.open("rb") as fh:
        return fh.read()


def _read_text(path: Path) -> str:
    with path.open("r", encoding="utf-8") as fh:
        return fh.read()


def _put_uvarint(buf: bytearray, n: int) -> None:
    while n >= 0x80:
        buf.append((n & 0x7F) | 0x80)
        n >>= 7
    buf.append(n)


def _get_uvarint(data: bytes, pos: int) -> tuple[int, int]:
    shift = 0
    val = 0
    while True:
        b = data[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            return val, pos
        shift += 7


# ---------------------------------------------------------------------------
# Suite A: Discover Universal Law & Dump-Streams Audit
# ---------------------------------------------------------------------------


def _pack_discover_hypothesis(kind: str, meta: dict[str, Any]) -> bytes:
    """Serialize a Discover hypothesis into canonical packed binary bytes."""
    if kind == "linear":
        weights = [float(x.strip()) for x in meta["w"].split(",") if x.strip()]
        return struct.pack(f"<BB{len(weights)}f", 1, len(weights), *weights)
    if kind == "Quad":
        return _DISC_QUAD.pack(2, meta["rows"], meta["active_cols"], meta.get("diag_ratio", 0.0))
    if kind == "Log":
        return _DISC_LOG.pack(3, meta["rows"], meta["active_cols"])
    if kind == "Period":
        return _DISC_PERIOD.pack(4, meta["rows"], meta["active_cols"], meta["col"], meta["p_hat"])
    raise ValueError(f"Unknown Discover hypothesis kind: {kind}")


def parse_discover_universal(output: str) -> list[dict[str, Any]]:
    """Parse all [UNIVERSAL: ...] blocks and apply canonical packed-binary law MDL."""
    worlds: list[dict[str, Any]] = []
    current: dict[str, Any] | None = None

    hdr_re = re.compile(
        r"^\[UNIVERSAL:\s*(.+?)\]\s+rows=(\d+)\s+cols=(\d+)->(\d+)\s+active\s+\|\s+indep_dim=(\d+)"
    )
    lin_re = re.compile(r"^\s*Linear laws=(\d+)\s+\(base=([0-9.]+)\s+b\)(.*)$")
    lin_item_re = re.compile(r"L(\d+)\(cancel=([0-9.]+),\s*bits=([0-9.]+),\s*w=\[([^\]]+)\]\)")
    quad_log_re = re.compile(
        r"^\s*Quad law=(true|false)\s+\(cancel=([0-9.]+),\s*([0-9.]+)/([0-9.]+)\s+b,\s*gain=([0-9.]+)%(?:,\s*diag_ratio=([0-9.]+))?\)\s+\|\s+Log law=(true|false)\s+\(cancel=([0-9.]+),\s*([0-9.]+)/([0-9.]+)\s+b,\s*gain=([0-9.]+)%\)"
    )
    per_re = re.compile(
        r"^\s*Period=(true|false)\s+\(col=(\d+),\s*P_hat=([0-9.]+),\s*([0-9.]+)\s+vs\s+([0-9.]+)\s+b,\s*([-0-9.]+)%\)"
    )

    for line in output.splitlines():
        m = hdr_re.match(line)
        if m:
            if current is not None:
                worlds.append(current)
            current = {
                "world": m.group(1),
                "rows": int(m.group(2)),
                "cols": int(m.group(3)),
                "active_cols": int(m.group(4)),
                "indep_dim": int(m.group(5)),
                "linear_laws": [],
                "base_bits": 0.0,
                "quad": {},
                "log": {},
                "period": {},
            }
            continue
        if current is None:
            continue

        ml = lin_re.match(line)
        if ml:
            current["base_bits"] = float(ml.group(2))
            for li in lin_item_re.finditer(ml.group(3)):
                current["linear_laws"].append(
                    {
                        "id": int(li.group(1)),
                        "cancel": float(li.group(2)),
                        "discover_bits": float(li.group(3)),
                        "w": li.group(4),
                    }
                )
            continue

        mq = quad_log_re.match(line)
        if mq:
            current["quad"] = {
                "found": mq.group(1) == "true",
                "cancel": float(mq.group(2)),
                "res_bits": float(mq.group(3)),
                "raw_bits": float(mq.group(4)),
                "gain_pct": float(mq.group(5)),
                "diag_ratio": float(mq.group(6)) if mq.group(6) is not None else 0.0,
            }
            current["log"] = {
                "found": mq.group(7) == "true",
                "cancel": float(mq.group(8)),
                "res_bits": float(mq.group(9)),
                "raw_bits": float(mq.group(10)),
                "gain_pct": float(mq.group(11)),
            }
            continue

        mp = per_re.match(line)
        if mp:
            current["period"] = {
                "found": mp.group(1) == "true",
                "col": int(mp.group(2)),
                "p_hat": float(mp.group(3)),
                "res_bits": float(mp.group(4)),
                "raw_bits": float(mp.group(5)),
                "gain_pct": float(mp.group(6)),
            }

    if current is not None:
        worlds.append(current)

    for w in worlds:
        candidates: list[dict[str, Any]] = []
        for lin in w["linear_laws"]:
            spec_bytes = _pack_discover_hypothesis("linear", lin)
            est_res_bits = max(lin["discover_bits"], w["base_bits"] * lin["cancel"])
            law_bits = len(spec_bytes) * 8
            candidates.append(
                {
                    "kind": f"Linear_L{lin['id']}",
                    "law_spec_bytes": len(spec_bytes),
                    "law_spec_bits": law_bits,
                    "raw_bits": w["base_bits"],
                    "res_bits": round(est_res_bits, 1),
                    "total_bits": round(law_bits + est_res_bits, 1),
                    "net_gain_bits": round(w["base_bits"] - (law_bits + est_res_bits), 1),
                }
            )
        for key, label in (("quad", "Quad"), ("log", "Log"), ("period", "Period")):
            info = w.get(key, {})
            if info.get("found"):
                meta = {
                    "rows": w["rows"],
                    "active_cols": w["active_cols"],
                    "diag_ratio": info.get("diag_ratio", 0.0),
                    "col": info.get("col", 0),
                    "p_hat": info.get("p_hat", 0.0),
                }
                spec_bytes = _pack_discover_hypothesis(label, meta)
                law_bits = len(spec_bytes) * 8
                raw_b = info["raw_bits"]
                res_b = info["res_bits"]
                candidates.append(
                    {
                        "kind": label,
                        "law_spec_bytes": len(spec_bytes),
                        "law_spec_bits": law_bits,
                        "raw_bits": raw_b,
                        "res_bits": res_b,
                        "total_bits": round(law_bits + res_b, 1),
                        "net_gain_bits": round(raw_b - (law_bits + res_b), 1),
                    }
                )

        if not candidates:
            w["verdict"] = "PROPERLY_REJECTED_NO_LAW"
            w["best_law"] = None
        else:
            best = max(candidates, key=lambda c: c["net_gain_bits"])
            w["best_law"] = best
            w["candidates"] = candidates
            w["verdict"] = "VERIFIED_LAW" if best["net_gain_bits"] > 0 else "OVERFIT_ALERT"

    return worlds


def run_discover_audit() -> dict[str, Any]:
    """Audit `discover universal --world all` and `discover dump-streams` via INFO MDL."""
    if not DISCOVER_BIN.is_file():
        raise FileNotFoundError(f"Missing Discover binary: {DISCOVER_BIN}")

    proc = subprocess.run(
        [str(DISCOVER_BIN), "universal", "--world", "all", "--json"],
        cwd=str(DISCOVER_DIR),
        check=True,
        capture_output=True,
        text=True,
    )
    worlds = parse_discover_universal(proc.stdout)

    with tempfile.TemporaryDirectory(prefix="discover_streams_") as tmp:
        tmp_dir = Path(tmp)
        subprocess.run(
            [str(DISCOVER_BIN), "dump-streams", str(tmp_dir), "--samples", "65536", "--seed", "77"],
            cwd=str(DISCOVER_DIR),
            check=True,
            capture_output=True,
            text=True,
        )
        raw_p = tmp_dir / "target_raw_time.bin"
        quot_p = tmp_dir / "target_folded_quotient.bin"
        kt_raw = eval_kt(raw_p)
        kt_quot = eval_kt(quot_p)
        raw_data = _read_bytes(raw_p)
        quot_data = _read_bytes(quot_p)
        quot_spec = _DISC_QUOT.pack(b"FQPR", 1.73)
        law_quot = eval_law_mdl(raw_data, quot_spec, quot_data)

    overfits = [w["world"] for w in worlds if w["verdict"] == "OVERFIT_ALERT"]
    return {
        "worlds_count": len(worlds),
        "overfit_alerts": overfits,
        "worlds": worlds,
        "dump_streams_64k": {
            "raw_time_kt": kt_raw,
            "folded_quotient_kt": kt_quot,
            "quotient_law_mdl": law_quot,
        },
    }


# ---------------------------------------------------------------------------
# Suite B: Lossless Reversible Canonical Schema + Value Codec (LSCH4)
# ---------------------------------------------------------------------------


def _lex_json(raw: bytes) -> tuple[list[tuple[bytes, bytes]], bytes]:
    pos = 0
    ws = b""
    tokens: list[tuple[bytes, bytes]] = []
    for m in _JSON_TOKEN_RE.finditer(raw):
        if m.start() != pos:
            raise ValueError(f"Invalid JSON byte sequence at offset {pos}")
        pos = m.end()
        tok = m.group(0)
        if tok[:1] in b" \t\r\n":
            ws += tok
        else:
            if b"\n" in tok or b"\x00" in tok:
                raise ValueError("JSON token contains unescaped newline or NUL")
            tokens.append((ws, tok))
            ws = b""
    if pos != len(raw):
        raise ValueError(f"Trailing unparsed bytes at offset {pos}")
    return tokens, ws


def _parse_json_ast(raw: bytes) -> tuple[tuple[Any, ...], bytes]:
    toks, eof_ws = _lex_json(raw)
    pos = 0

    def pval() -> tuple[Any, ...]:
        nonlocal pos
        pre, tok = toks[pos]
        pos += 1
        if tok == b"{":
            items: list[tuple[bytes, bytes, bytes, tuple[Any, ...], bytes, bytes]] = []
            if toks[pos][1] == b"}":
                c_pre, _ = toks[pos]
                pos += 1
                return ("obj", pre, items, c_pre)
            while True:
                k_pre, k_tok = toks[pos]
                pos += 1
                col_pre, col_tok = toks[pos]
                pos += 1
                if col_tok != b":":
                    raise ValueError("Expected ':' in JSON object")
                val = pval()
                sep_pre, sep_tok = toks[pos]
                pos += 1
                items.append((k_pre, k_tok, col_pre, val, sep_pre, sep_tok))
                if sep_tok == b"}":
                    break
                if sep_tok != b",":
                    raise ValueError("Expected ',' or '}' in JSON object")
            return ("obj", pre, items, b"")
        if tok == b"[":
            items_a: list[tuple[tuple[Any, ...], bytes, bytes]] = []
            if toks[pos][1] == b"]":
                c_pre, _ = toks[pos]
                pos += 1
                return ("arr", pre, items_a, c_pre)
            while True:
                val = pval()
                sep_pre, sep_tok = toks[pos]
                pos += 1
                items_a.append((val, sep_pre, sep_tok))
                if sep_tok == b"]":
                    break
                if sep_tok != b",":
                    raise ValueError("Expected ',' or ']' in JSON array")
            return ("arr", pre, items_a, b"")
        return ("lit", pre, tok)

    ast = pval()
    if pos != len(toks):
        raise ValueError("Unexpected trailing JSON tokens")
    return ast, eof_ws


def _detect_json_format(raw: bytes, ast: tuple[Any, ...]) -> int:
    def render_compact(node: tuple[Any, ...]) -> bytes:
        if node[0] == "lit":
            return node[2]
        if node[0] == "obj":
            return b"{" + b",".join(it[1] + b":" + render_compact(it[3]) for it in node[2]) + b"}"
        return b"[" + b",".join(render_compact(it[0]) for it in node[2]) + b"]"

    if render_compact(ast) == raw:
        return _FMT_COMPACT

    def render_indent2(node: tuple[Any, ...], depth: int = 0) -> bytes:
        if node[0] == "lit":
            return node[2]
        if node[0] == "obj":
            if not node[2]:
                return b"{}"
            ind = b"  " * (depth + 1)
            parts = [ind + it[1] + b": " + render_indent2(it[3], depth + 1) for it in node[2]]
            return b"{\n" + b",\n".join(parts) + b"\n" + b"  " * depth + b"}"
        if not node[2]:
            return b"[]"
        ind = b"  " * (depth + 1)
        parts = [ind + render_indent2(it[0], depth + 1) for it in node[2]]
        return b"[\n" + b",\n".join(parts) + b"\n" + b"  " * depth + b"]"

    if render_indent2(ast) + b"\n" == raw:
        return _FMT_INDENT2_NL
    return _FMT_CUSTOM_WS


def _is_exact_17g_float_col(vals: list[bytes]) -> bool:
    if len(vals) < 32:
        return False
    if sum(len(v) for v in vals) <= 10 * len(vals):
        return False
    for v in vals:
        if v[:1] == b'"' or b"." not in v:
            return False
        try:
            x = float(v)
            packed = struct.pack("<d", x)
            (unpacked,) = struct.unpack("<d", packed)
            if ("%.17g" % unpacked).encode("ascii") != v:
                return False
        except (ValueError, OverflowError, struct.error):
            return False
    return True


def _is_nonempty_quoted_str_col(vals: list[bytes]) -> bool:
    if not vals:
        return False
    return all(len(v) > 2 and v[:1] == b'"' and v[-1:] == b'"' for v in vals)


def _encode_ws_rle(ws_tokens: list[bytes], ws_map: dict[bytes, int]) -> bytes:
    out = bytearray()
    i = 0
    n = len(ws_tokens)
    while i < n:
        wid = ws_map[ws_tokens[i]]
        run = 1
        while i + run < n and ws_map[ws_tokens[i + run]] == wid:
            run += 1
        if run >= 3:
            if wid < 128:
                out.append(0x80 | wid)
            else:
                out.append(0xFF)
                _put_uvarint(out, wid)
            _put_uvarint(out, run)
        else:
            for _ in range(run):
                if wid < 128:
                    out.append(wid)
                else:
                    out.append(0xFE)
                    _put_uvarint(out, wid)
        i += run
    return bytes(out)


def _decode_ws_rle(ws_raw: bytes, ws_list: list[bytes]) -> list[bytes]:
    tokens: list[bytes] = []
    wp = 0
    n = len(ws_raw)
    while wp < n:
        b = ws_raw[wp]
        wp += 1
        if b == 0xFF:
            wid, wp = _get_uvarint(ws_raw, wp)
            run, wp = _get_uvarint(ws_raw, wp)
            tokens.extend([ws_list[wid]] * run)
        elif b == 0xFE:
            wid, wp = _get_uvarint(ws_raw, wp)
            tokens.append(ws_list[wid])
        elif b & 0x80:
            wid = b & 0x7F
            run, wp = _get_uvarint(ws_raw, wp)
            tokens.extend([ws_list[wid]] * run)
        else:
            tokens.append(ws_list[b])
    return tokens


def encode_json_schema(raw: bytes, *, min_occ: int = 4) -> tuple[bytes, bytes]:
    """Decompose raw JSON bytes into compact binary `law_spec` + columnar `residual`."""
    ast, eof_ws = _parse_json_ast(raw)
    fmt = _detect_json_format(raw, ast)

    key_counts: Counter[bytes] = Counter()
    shape_counts: Counter[tuple[bytes, ...]] = Counter()
    path_counts: Counter[tuple[bytes, ...]] = Counter()

    def pass1(node: tuple[Any, ...], path: tuple[bytes, ...]) -> None:
        if node[0] == "lit":
            path_counts[path] += 1
        elif node[0] == "obj":
            ks = tuple(it[1][1:-1] for it in node[2])
            shape_counts[ks] += 1
            for k in ks:
                key_counts[k] += 1
            for it in node[2]:
                pass1(it[3], path + (it[1],))
        elif node[0] == "arr":
            items = node[2]
            n = len(items)
            is_tup = (
                n >= 2
                and all(
                    it[0][0] == "arr"
                    and 2 <= len(it[0][2]) <= 8
                    and all(c[0][0] == "lit" for c in it[0][2])
                    for it in items
                )
                and len({len(it[0][2]) for it in items}) == 1
            )
            if is_tup:
                for it in items:
                    for j, c in enumerate(it[0][2]):
                        pass1(c[0], path + (f"[{j}]".encode("ascii"),))
            else:
                is_small_tup = 2 <= n <= 8 and all(it[0][0] == "lit" for it in items)
                for j, it in enumerate(items):
                    sub = f"[{j}]".encode("ascii") if is_small_tup else b"[]"
                    pass1(it[0], path + (sub,))

    pass1(ast, ())

    rep_shapes = [ks for ks, c in shape_counts.most_common() if c >= min_occ and len(ks) > 0]
    shape_to_id = {ks: i for i, ks in enumerate(rep_shapes)}

    schema_key_set: set[bytes] = set()
    for ks in rep_shapes:
        schema_key_set.update(ks)
    for k, c in key_counts.items():
        if c >= min_occ:
            schema_key_set.add(k)
    schema_keys = sorted(schema_key_set, key=lambda k: (-key_counts[k], k))
    key_to_id = {k: i for i, k in enumerate(schema_keys)}

    rep_paths: dict[tuple[bytes, ...], int] = {}
    cols: list[list[bytes]] = [[]]  # cols[0] holds singleton leaf values

    def get_cid(path: tuple[bytes, ...]) -> int:
        if path_counts[path] < 2:
            return 0
        if path not in rep_paths:
            rep_paths[path] = len(cols)
            cols.append([])
        return rep_paths[path]

    singleton_keys: list[bytes] = []
    struct_buf = bytearray()
    ws_tokens: list[bytes] = []
    ws_patterns: dict[tuple[bytes, ...], int] = {}
    ws_pat_list: list[tuple[bytes, ...]] = []

    def intern_wspat(tup: tuple[bytes, ...]) -> int:
        if tup not in ws_patterns:
            ws_patterns[tup] = len(ws_pat_list)
            ws_pat_list.append(tup)
        return ws_patterns[tup]

    def emit_ws(w: bytes) -> None:
        if fmt == _FMT_CUSTOM_WS:
            ws_tokens.append(w)

    def emit_node(node: tuple[Any, ...], path: tuple[bytes, ...]) -> None:
        kind = node[0]
        emit_ws(node[1])
        if kind == "lit":
            cid = get_cid(path)
            cols[cid].append(node[2])
            if cid == 0:
                struct_buf.append(_OP_LIT_SINGLETON)
            else:
                struct_buf.append(_OP_LIT_COL)
                _put_uvarint(struct_buf, cid)
            return
        if kind == "obj":
            items = node[2]
            if not items:
                emit_ws(node[3])
                struct_buf.append(_OP_OBJ_EMPTY)
                return
            ks = tuple(it[1][1:-1] for it in items)
            if ks in shape_to_id:
                tid = shape_to_id[ks]
                struct_buf.append(_OP_OBJ_TMPL)
                _put_uvarint(struct_buf, tid)
                for k_pre, k_tok, col_pre, val, sep_pre, _ in items:
                    emit_ws(k_pre)
                    emit_ws(col_pre)
                    emit_node(val, path + (k_tok,))
                    emit_ws(sep_pre)
            else:
                struct_buf.append(_OP_OBJ_CUSTOM)
                _put_uvarint(struct_buf, len(items))
                for k_pre, k_tok, col_pre, val, sep_pre, _ in items:
                    emit_ws(k_pre)
                    kb = k_tok[1:-1]
                    if kb in key_to_id:
                        _put_uvarint(struct_buf, key_to_id[kb] + 1)
                    else:
                        _put_uvarint(struct_buf, 0)
                        singleton_keys.append(k_tok)
                    emit_ws(col_pre)
                    emit_node(val, path + (k_tok,))
                    emit_ws(sep_pre)
            return

        items = node[2]
        if not items:
            emit_ws(node[3])
            struct_buf.append(_OP_ARR_EMPTY)
            return
        n = len(items)

        # Uniform scalar array
        if n >= 2 and all(it[0][0] == "lit" for it in items):
            if fmt != _FMT_CUSTOM_WS or (
                len({it[0][1] for it in items}) == 1 and len({it[1] for it in items[:-1]}) <= 1
            ):
                cid = get_cid(path + (b"[]",))
                struct_buf.append(_OP_ARR_UNIFORM_LIT)
                _put_uvarint(struct_buf, n)
                _put_uvarint(struct_buf, cid)
                if fmt == _FMT_CUSTOM_WS:
                    pat = (items[0][0][1], items[0][1] if n > 1 else b"", items[-1][1])
                    _put_uvarint(struct_buf, intern_wspat(pat))
                for val, _, _ in items:
                    cols[cid].append(val[2])
                return

        # Uniform object array matching a schema template
        if n >= 2 and all(
            it[0][0] == "obj" and tuple(x[1][1:-1] for x in it[0][2]) in shape_to_id
            for it in items
        ):
            tids = {shape_to_id[tuple(x[1][1:-1] for x in it[0][2])] for it in items}
            if len(tids) == 1:
                tid = next(iter(tids))
                all_lits = all(all(x[3][0] == "lit" for x in it[0][2]) for it in items)
                if all_lits and (
                    fmt != _FMT_CUSTOM_WS
                    or (
                        len({it[0][1] for it in items}) == 1
                        and len({it[1] for it in items[:-1]}) <= 1
                        and len({tuple((x[0], x[2], x[3][1], x[4]) for x in it[0][2]) for it in items}) == 1
                    )
                ):
                    struct_buf.append(_OP_ARR_FLAT_TMPL)
                    _put_uvarint(struct_buf, n)
                    _put_uvarint(struct_buf, tid)
                    cids = [get_cid(path + (b"[]", x[1])) for x in items[0][0][2]]
                    for cid in cids:
                        _put_uvarint(struct_buf, cid)
                    if fmt == _FMT_CUSTOM_WS:
                        it0 = items[0]
                        flat_t = (
                            it0[0][1],
                            it0[1] if n > 1 else b"",
                            items[-1][1],
                        ) + tuple(b for x in it0[0][2] for b in (x[0], x[2], x[3][1], x[4]))
                        _put_uvarint(struct_buf, intern_wspat(flat_t))
                    for val, _, _ in items:
                        for j, x in enumerate(val[2]):
                            cols[cids[j]].append(x[3][2])
                    return

                struct_buf.append(_OP_ARR_TMPL)
                _put_uvarint(struct_buf, n)
                _put_uvarint(struct_buf, tid)
                for val, sep_pre, _ in items:
                    emit_ws(val[1])
                    for k_pre, k_tok, col_pre, cval, csep_pre, _ in val[2]:
                        emit_ws(k_pre)
                        emit_ws(col_pre)
                        emit_node(cval, path + (b"[]", k_tok))
                        emit_ws(csep_pre)
                    emit_ws(sep_pre)
                return

        # Uniform fixed-length tuple of scalars (e.g., [row, col, val])
        if n >= 2 and all(
            it[0][0] == "arr"
            and 2 <= len(it[0][2]) <= 8
            and all(c[0][0] == "lit" for c in it[0][2])
            for it in items
        ):
            lens = {len(it[0][2]) for it in items}
            if len(lens) == 1:
                k = next(iter(lens))
                if fmt != _FMT_CUSTOM_WS or (
                    len({it[0][1] for it in items}) == 1
                    and len({it[1] for it in items[:-1]}) <= 1
                    and len({tuple((c[0][1], c[1]) for c in it[0][2]) for it in items}) == 1
                ):
                    struct_buf.append(_OP_ARR_UNIFORM_TUP)
                    _put_uvarint(struct_buf, n)
                    _put_uvarint(struct_buf, k)
                    cids = [get_cid(path + (f"[{j}]".encode("ascii"),)) for j in range(k)]
                    for cid in cids:
                        _put_uvarint(struct_buf, cid)
                    if fmt == _FMT_CUSTOM_WS:
                        it0 = items[0]
                        flat_t = (
                            it0[0][1],
                            it0[1] if n > 1 else b"",
                            items[-1][1],
                        ) + tuple(b for c in it0[0][2] for b in (c[0][1], c[1]))
                        _put_uvarint(struct_buf, intern_wspat(flat_t))
                    for val, _, _ in items:
                        for j, (cval, _, _) in enumerate(val[2]):
                            cols[cids[j]].append(cval[2])
                    return

        struct_buf.append(_OP_ARR_GENERAL)
        _put_uvarint(struct_buf, n)
        is_small_tup = 2 <= n <= 8 and all(it[0][0] == "lit" for it in items)
        for j, (val, sep_pre, _) in enumerate(items):
            sub = f"[{j}]".encode("ascii") if is_small_tup else b"[]"
            emit_node(val, path + (sub,))
            emit_ws(sep_pre)

    emit_node(ast, ())
    if fmt == _FMT_CUSTOM_WS:
        ws_tokens.append(eof_ws)

    # Select per-column encoding
    col_modes: list[int] = []
    col_payloads: list[tuple[int, bytes]] = []
    for cid, col in enumerate(cols):
        if cid > 0 and _is_exact_17g_float_col(col):
            col_modes.append(_COL_F64_BP)
            raw_d = b"".join(struct.pack("<d", float(v)) for v in col)
            bp = b"".join(bytes(raw_d[plane::8]) for plane in range(8))
            col_payloads.append((len(col), bp))
        elif cid > 0 and _is_nonempty_quoted_str_col(col):
            col_modes.append(_COL_STR_UNQUOTED)
            col_payloads.append((len(col), b"\n".join(v[1:-1] for v in col)))
        else:
            col_modes.append(_COL_UTF8)
            col_payloads.append((len(col), b"\n".join(col)))

    # Pack compact binary law_spec
    law = bytearray(MAGIC_LSCH)
    law.append(fmt)
    _put_uvarint(law, len(schema_keys))
    for k in schema_keys:
        _put_uvarint(law, len(k))
        law.extend(k)
    _put_uvarint(law, len(rep_shapes))
    for ks in rep_shapes:
        _put_uvarint(law, len(ks))
        for k in ks:
            _put_uvarint(law, key_to_id[k])
    _put_uvarint(law, len(cols))

    # Pack col_modes at 2 bits per column
    n_mode_bytes = (len(cols) * 2 + 7) // 8
    mode_bytes = bytearray(n_mode_bytes)
    for cid, m in enumerate(col_modes):
        bit_pos = cid * 2
        mode_bytes[bit_pos >> 3] |= (m & 0x3) << (bit_pos & 7)
    law.extend(mode_bytes)

    ws_stream = b""
    if fmt == _FMT_CUSTOM_WS:
        ws_counts: Counter[bytes] = Counter(ws_tokens)
        for pat in ws_pat_list:
            for w in pat:
                ws_counts[w] += 1
        ws_list = [w for w, _ in ws_counts.most_common()]
        ws_map = {w: i for i, w in enumerate(ws_list)}
        _put_uvarint(law, len(ws_list))
        for w in ws_list:
            _put_uvarint(law, len(w))
            law.extend(w)
        _put_uvarint(law, len(ws_pat_list))
        for pat in ws_pat_list:
            _put_uvarint(law, len(pat))
            for w in pat:
                _put_uvarint(law, ws_map[w])
        ws_stream = _encode_ws_rle(ws_tokens, ws_map)

    # Pack residual: NUL-separated UTF-8 streams (zero framing noise), then binary float64 planes, ws, struct
    res = bytearray()
    res.extend(b"\n".join(singleton_keys))
    res.append(0)
    for cid, (_, payload) in enumerate(col_payloads):
        if col_modes[cid] in (_COL_UTF8, _COL_STR_UNQUOTED):
            res.extend(payload)
            res.append(0)
    for cid, (cnt, _) in enumerate(col_payloads):
        if col_modes[cid] == _COL_F64_BP:
            _put_uvarint(res, cnt)
    for cid, (_, payload) in enumerate(col_payloads):
        if col_modes[cid] == _COL_F64_BP:
            res.extend(payload)
    if fmt == _FMT_CUSTOM_WS:
        res.extend(ws_stream)
    res.extend(struct_buf)
    res.extend(_TRAILER_LSCH.pack(len(struct_buf), len(ws_stream)))
    return bytes(law), bytes(res)


def decode_json_schema(law: bytes, res: bytes) -> bytes:
    """Reconstruct exact raw JSON bytes from `(law_spec, residual)`."""
    if law[:5] != MAGIC_LSCH:
        raise ValueError("Invalid LSCH4 header")
    fmt = law[5]
    p = 6

    n_keys, p = _get_uvarint(law, p)
    schema_keys: list[bytes] = []
    for _ in range(n_keys):
        kl, p = _get_uvarint(law, p)
        schema_keys.append(law[p : p + kl])
        p += kl

    n_shapes, p = _get_uvarint(law, p)
    rep_shapes: list[list[bytes]] = []
    for _ in range(n_shapes):
        nf, p = _get_uvarint(law, p)
        kids: list[bytes] = []
        for _ in range(nf):
            kid, p = _get_uvarint(law, p)
            kids.append(schema_keys[kid])
        rep_shapes.append(kids)

    n_cols, p = _get_uvarint(law, p)
    n_mode_bytes = (n_cols * 2 + 7) // 8
    mode_bytes = law[p : p + n_mode_bytes]
    p += n_mode_bytes
    col_modes = [((mode_bytes[(c * 2) >> 3] >> ((c * 2) & 7)) & 0x3) for c in range(n_cols)]

    ws_list: list[bytes] = []
    ws_pats: list[tuple[bytes, ...]] = []
    if fmt == _FMT_CUSTOM_WS:
        nw, p = _get_uvarint(law, p)
        for _ in range(nw):
            wl, p = _get_uvarint(law, p)
            ws_list.append(law[p : p + wl])
            p += wl
        npats, p = _get_uvarint(law, p)
        for _ in range(npats):
            plen, p = _get_uvarint(law, p)
            pat: list[bytes] = []
            for _ in range(plen):
                wid, p = _get_uvarint(law, p)
                pat.append(ws_list[wid])
            ws_pats.append(tuple(pat))
    if p != len(law):
        raise ValueError("Unconsumed bytes in LSCH4 law_spec")

    slen, wlen = _TRAILER_LSCH.unpack_from(res, len(res) - _TRAILER_LSCH.size)
    body_end = len(res) - _TRAILER_LSCH.size
    struct_buf = res[body_end - slen : body_end]
    ws_end = body_end - slen
    ws_raw = res[ws_end - wlen : ws_end]
    data_end = ws_end - wlen

    ws_tokens = _decode_ws_rle(ws_raw, ws_list) if fmt == _FMT_CUSTOM_WS else []

    n_text_cols = sum(1 for m in col_modes if m in (_COL_UTF8, _COL_STR_UNQUOTED))
    parts = res[:data_end].split(b"\x00", 1 + n_text_cols)
    if len(parts) != 2 + n_text_cols:
        raise ValueError("Corrupt NUL-delimited residual sections")
    sk_blob = parts[0]
    sk_list = sk_blob.split(b"\n") if sk_blob else []
    text_blobs = parts[1 : 1 + n_text_cols]
    bin_tail = parts[1 + n_text_cols]

    f64_cids = [c for c, m in enumerate(col_modes) if m == _COL_F64_BP]
    bp_pos = 0
    f64_counts: dict[int, int] = {}
    for c in f64_cids:
        cnt, bp_pos = _get_uvarint(bin_tail, bp_pos)
        f64_counts[c] = cnt
    f64_cols: dict[int, list[bytes]] = {}
    for c in f64_cids:
        cnt = f64_counts[c]
        bp = bin_tail[bp_pos : bp_pos + 8 * cnt]
        bp_pos += 8 * cnt
        raw_d = bytearray(8 * cnt)
        for plane in range(8):
            raw_d[plane::8] = bp[plane * cnt : (plane + 1) * cnt]
        vals: list[bytes] = []
        for idx in range(cnt):
            (x,) = struct.unpack_from("<d", raw_d, idx * 8)
            vals.append(("%.17g" % x).encode("ascii"))
        f64_cols[c] = vals
    if bp_pos != len(bin_tail):
        raise ValueError("Unconsumed binary float64 residual bytes")

    cols: list[list[bytes]] = []
    tidx = 0
    for c in range(n_cols):
        mode = col_modes[c]
        if mode == _COL_UTF8:
            tb = text_blobs[tidx]
            tidx += 1
            cols.append(tb.split(b"\n") if tb else [])
        elif mode == _COL_STR_UNQUOTED:
            tb = text_blobs[tidx]
            tidx += 1
            cols.append([b'"' + v + b'"' for v in tb.split(b"\n")] if tb else [])
        else:
            cols.append(f64_cols[c])

    col_idx = [0] * n_cols
    sk_idx = 0
    sp = 0
    wsp = 0

    def next_ws() -> bytes:
        nonlocal wsp
        if fmt == _FMT_CUSTOM_WS:
            w = ws_tokens[wsp]
            wsp += 1
            return w
        return b""

    def next_col(cid: int) -> bytes:
        v = cols[cid][col_idx[cid]]
        col_idx[cid] += 1
        return v

    out = bytearray()

    def dec_node(depth: int) -> None:
        nonlocal sp, sk_idx
        op = struct_buf[sp]
        sp += 1
        if fmt == _FMT_CUSTOM_WS:
            out.extend(next_ws())

        if op == _OP_LIT_SINGLETON:
            out.extend(next_col(0))
        elif op == _OP_LIT_COL:
            cid, sp = _get_uvarint(struct_buf, sp)
            out.extend(next_col(cid))
        elif op == _OP_OBJ_EMPTY:
            out.extend(b"{" + next_ws() + b"}" if fmt == _FMT_CUSTOM_WS else b"{}")
        elif op == _OP_OBJ_TMPL:
            tid, sp = _get_uvarint(struct_buf, sp)
            keys = rep_shapes[tid]
            out.extend(b"{\n" if fmt == _FMT_INDENT2_NL else b"{")
            ind = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            for i, kb in enumerate(keys):
                out.extend(ind if fmt == _FMT_INDENT2_NL else next_ws())
                out.extend(b'"' + kb + b'"')
                out.extend(
                    b": " if fmt == _FMT_INDENT2_NL else (next_ws() + b":" if fmt == _FMT_CUSTOM_WS else b":")
                )
                dec_node(depth + 1)
                if fmt == _FMT_CUSTOM_WS:
                    out.extend(next_ws())
                if i + 1 < len(keys):
                    out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
            out.extend(b"\n" + b"  " * depth + b"}" if fmt == _FMT_INDENT2_NL else b"}")
        elif op == _OP_OBJ_CUSTOM:
            nf, sp = _get_uvarint(struct_buf, sp)
            out.extend(b"{\n" if fmt == _FMT_INDENT2_NL else b"{")
            ind = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            for i in range(nf):
                kid, sp = _get_uvarint(struct_buf, sp)
                out.extend(ind if fmt == _FMT_INDENT2_NL else next_ws())
                if kid == 0:
                    out.extend(sk_list[sk_idx])
                    sk_idx += 1
                else:
                    out.extend(b'"' + schema_keys[kid - 1] + b'"')
                out.extend(
                    b": " if fmt == _FMT_INDENT2_NL else (next_ws() + b":" if fmt == _FMT_CUSTOM_WS else b":")
                )
                dec_node(depth + 1)
                if fmt == _FMT_CUSTOM_WS:
                    out.extend(next_ws())
                if i + 1 < nf:
                    out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
            out.extend(b"\n" + b"  " * depth + b"}" if fmt == _FMT_INDENT2_NL else b"}")
        elif op == _OP_ARR_EMPTY:
            out.extend(b"[" + next_ws() + b"]" if fmt == _FMT_CUSTOM_WS else b"[]")
        elif op == _OP_ARR_UNIFORM_LIT:
            n, sp = _get_uvarint(struct_buf, sp)
            cid, sp = _get_uvarint(struct_buf, sp)
            if fmt == _FMT_CUSTOM_WS:
                pid, sp = _get_uvarint(struct_buf, sp)
                pre_el, sep_el, close_ws = ws_pats[pid]
            else:
                pre_el = sep_el = close_ws = b""
            out.extend(b"[\n" if fmt == _FMT_INDENT2_NL else b"[")
            ind = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            for r in range(n):
                if fmt == _FMT_INDENT2_NL:
                    out.extend(ind)
                elif fmt == _FMT_CUSTOM_WS:
                    out.extend(pre_el)
                out.extend(next_col(cid))
                if r + 1 < n:
                    out.extend(
                        b",\n" if fmt == _FMT_INDENT2_NL else (sep_el + b"," if fmt == _FMT_CUSTOM_WS else b",")
                    )
                elif fmt == _FMT_CUSTOM_WS:
                    out.extend(close_ws)
            out.extend(b"\n" + b"  " * depth + b"]" if fmt == _FMT_INDENT2_NL else b"]")
        elif op == _OP_ARR_FLAT_TMPL:
            n, sp = _get_uvarint(struct_buf, sp)
            tid, sp = _get_uvarint(struct_buf, sp)
            keys = rep_shapes[tid]
            cids: list[int] = []
            for _ in range(len(keys)):
                c, sp = _get_uvarint(struct_buf, sp)
                cids.append(c)
            if fmt == _FMT_CUSTOM_WS:
                pid, sp = _get_uvarint(struct_buf, sp)
                pat = ws_pats[pid]
                pre_obj, sep_obj, close_obj = pat[0], pat[1], pat[2]
                fws = [pat[3 + 4 * j : 3 + 4 * (j + 1)] for j in range(len(keys))]
            else:
                pre_obj = sep_obj = close_obj = b""
                fws = []
            out.extend(b"[\n" if fmt == _FMT_INDENT2_NL else b"[")
            ind1 = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            ind2 = b"  " * (depth + 2) if fmt == _FMT_INDENT2_NL else b""
            for r in range(n):
                if fmt == _FMT_INDENT2_NL:
                    out.extend(ind1 + b"{\n")
                elif fmt == _FMT_CUSTOM_WS:
                    out.extend(pre_obj + b"{")
                else:
                    out.extend(b"{")
                for j, kb in enumerate(keys):
                    out.extend(ind2 if fmt == _FMT_INDENT2_NL else (fws[j][0] if fmt == _FMT_CUSTOM_WS else b""))
                    out.extend(b'"' + kb + b'"')
                    out.extend(
                        b": "
                        if fmt == _FMT_INDENT2_NL
                        else (fws[j][1] + b":" + fws[j][2] if fmt == _FMT_CUSTOM_WS else b":")
                    )
                    out.extend(next_col(cids[j]))
                    if fmt == _FMT_CUSTOM_WS:
                        out.extend(fws[j][3])
                    if j + 1 < len(keys):
                        out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
                out.extend(b"\n" + ind1 + b"}" if fmt == _FMT_INDENT2_NL else b"}")
                if r + 1 < n:
                    out.extend(
                        b",\n" if fmt == _FMT_INDENT2_NL else (sep_obj + b"," if fmt == _FMT_CUSTOM_WS else b",")
                    )
                elif fmt == _FMT_CUSTOM_WS:
                    out.extend(close_obj)
            out.extend(b"\n" + b"  " * depth + b"]" if fmt == _FMT_INDENT2_NL else b"]")
        elif op == _OP_ARR_TMPL:
            n, sp = _get_uvarint(struct_buf, sp)
            tid, sp = _get_uvarint(struct_buf, sp)
            keys = rep_shapes[tid]
            out.extend(b"[\n" if fmt == _FMT_INDENT2_NL else b"[")
            ind1 = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            ind2 = b"  " * (depth + 2) if fmt == _FMT_INDENT2_NL else b""
            for r in range(n):
                out.extend(ind1 + b"{\n" if fmt == _FMT_INDENT2_NL else next_ws() + b"{")
                for j, kb in enumerate(keys):
                    out.extend(ind2 if fmt == _FMT_INDENT2_NL else next_ws())
                    out.extend(b'"' + kb + b'"')
                    out.extend(
                        b": " if fmt == _FMT_INDENT2_NL else (next_ws() + b":" if fmt == _FMT_CUSTOM_WS else b":")
                    )
                    dec_node(depth + 2)
                    if fmt == _FMT_CUSTOM_WS:
                        out.extend(next_ws())
                    if j + 1 < len(keys):
                        out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
                out.extend(b"\n" + ind1 + b"}" if fmt == _FMT_INDENT2_NL else b"}")
                if fmt == _FMT_CUSTOM_WS:
                    out.extend(next_ws())
                if r + 1 < n:
                    out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
            out.extend(b"\n" + b"  " * depth + b"]" if fmt == _FMT_INDENT2_NL else b"]")
        elif op == _OP_ARR_UNIFORM_TUP:
            n, sp = _get_uvarint(struct_buf, sp)
            k, sp = _get_uvarint(struct_buf, sp)
            cids = []
            for _ in range(k):
                c, sp = _get_uvarint(struct_buf, sp)
                cids.append(c)
            if fmt == _FMT_CUSTOM_WS:
                pid, sp = _get_uvarint(struct_buf, sp)
                pat = ws_pats[pid]
                pre_el, sep_el, close_ws = pat[0], pat[1], pat[2]
                cws = [(pat[3 + 2 * j], pat[4 + 2 * j]) for j in range(k)]
            else:
                pre_el = sep_el = close_ws = b""
                cws = []
            out.extend(b"[\n" if fmt == _FMT_INDENT2_NL else b"[")
            ind1 = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            ind2 = b"  " * (depth + 2) if fmt == _FMT_INDENT2_NL else b""
            for r in range(n):
                if fmt == _FMT_INDENT2_NL:
                    out.extend(ind1 + b"[\n")
                elif fmt == _FMT_CUSTOM_WS:
                    out.extend(pre_el + b"[")
                else:
                    out.extend(b"[")
                for j in range(k):
                    out.extend(ind2 if fmt == _FMT_INDENT2_NL else (cws[j][0] if fmt == _FMT_CUSTOM_WS else b""))
                    out.extend(next_col(cids[j]))
                    if fmt == _FMT_CUSTOM_WS:
                        out.extend(cws[j][1])
                    if j + 1 < k:
                        out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
                out.extend(b"\n" + ind1 + b"]" if fmt == _FMT_INDENT2_NL else b"]")
                if r + 1 < n:
                    out.extend(
                        b",\n" if fmt == _FMT_INDENT2_NL else (sep_el + b"," if fmt == _FMT_CUSTOM_WS else b",")
                    )
                elif fmt == _FMT_CUSTOM_WS:
                    out.extend(close_ws)
            out.extend(b"\n" + b"  " * depth + b"]" if fmt == _FMT_INDENT2_NL else b"]")
        elif op == _OP_ARR_GENERAL:
            n, sp = _get_uvarint(struct_buf, sp)
            out.extend(b"[\n" if fmt == _FMT_INDENT2_NL else b"[")
            ind = b"  " * (depth + 1) if fmt == _FMT_INDENT2_NL else b""
            for r in range(n):
                if fmt == _FMT_INDENT2_NL:
                    out.extend(ind)
                dec_node(depth + 1)
                if fmt == _FMT_CUSTOM_WS:
                    out.extend(next_ws())
                if r + 1 < n:
                    out.extend(b",\n" if fmt == _FMT_INDENT2_NL else b",")
            out.extend(b"\n" + b"  " * depth + b"]" if fmt == _FMT_INDENT2_NL else b"]")
        else:
            raise ValueError(f"Unknown LSCH4 opcode: {op}")

    dec_node(0)
    if fmt == _FMT_INDENT2_NL:
        out.extend(b"\n")
    elif fmt == _FMT_CUSTOM_WS:
        out.extend(next_ws())

    if sp != len(struct_buf):
        raise ValueError("Unconsumed bytes in LSCH4 struct_buf")
    if fmt == _FMT_CUSTOM_WS and wsp != len(ws_tokens):
        raise ValueError("Unconsumed whitespace tokens in LSCH4")
    return bytes(out)


def decode_domain_artifact(law_spec: bytes, residual: bytes) -> bytes:
    """Bit-exact reversible decoder for all Suite B domain encodings."""
    if law_spec[:5] == MAGIC_LSCH:
        return decode_json_schema(law_spec, residual)
    if law_spec[:4] == MAGIC_LFSR:
        _, seed, nbytes = _HDR_LFSR.unpack(law_spec)
        stream = _gen_lfsr23(seed, nbytes)
        if len(residual) != nbytes:
            raise ValueError(f"LFSR residual length {len(residual)} != {nbytes}")
        return bytes(stream[i] ^ residual[i] for i in range(nbytes))
    if law_spec[:4] == MAGIC_BINH:
        _, magic4, total_len = _HDR_BINH.unpack(law_spec)
        raw = magic4 + residual
        if len(raw) != total_len:
            raise ValueError(f"BINH decoded length {len(raw)} != {total_len}")
        return raw
    raise ValueError(f"Unknown law_spec magic: {law_spec[:8]!r}")


def _concat_json_dir(paths: list[Path]) -> bytes:
    bundle = []
    for p in sorted(paths):
        bundle.append({"file": p.name, "data": json.loads(_read_text(p))})
    return json.dumps(bundle, separators=(",", ":")).encode("utf-8")


def _select_best_json_decomposition(raw_bytes: bytes) -> tuple[bytes, bytes, dict[str, Any]]:
    """Evaluate MDL across compact schema thresholds and verify SHA-256 roundtrip."""
    best_eval: dict[str, Any] | None = None
    best_pair: tuple[bytes, bytes] | None = None
    for min_occ in (4, 9999):
        law_spec, residual = encode_json_schema(raw_bytes, min_occ=min_occ)
        decoded = decode_domain_artifact(law_spec, residual)
        if _sha256_bytes(decoded) != _sha256_bytes(raw_bytes):
            raise RuntimeError(f"LSCH4 roundtrip SHA-256 mismatch at min_occ={min_occ}")
        mdl = eval_law_mdl(raw_bytes, law_spec, residual)
        if best_eval is None or mdl["combined_bytes"] < best_eval["combined_bytes"]:
            best_eval = mdl
            best_pair = (law_spec, residual)
    assert best_pair is not None and best_eval is not None
    return best_pair[0], best_pair[1], best_eval


def collect_domain_artifacts() -> list[tuple[str, str, bytes, bytes, bytes, dict[str, Any]]]:
    """Collect all 12 domain artifacts with lossless `(law_spec, residual)` decompositions."""
    cases: list[tuple[str, str, bytes, bytes, bytes, dict[str, Any]]] = []

    def add_json_case(domain: str, desc: str, raw_bytes: bytes) -> None:
        law_spec, residual, pre_mdl = _select_best_json_decomposition(raw_bytes)
        cases.append((domain, desc, raw_bytes, law_spec, residual, pre_mdl))

    phy_files = sorted((NATURE_ROOT / "PHY" / "build").glob("discovered_*.json"))
    add_json_case("PHY", f"{len(phy_files)} build/discovered_*.json", _concat_json_dir(phy_files))

    chem_p = NATURE_ROOT / "CHEM" / "build" / "certs" / "h12_chain_12e12o.cert.json"
    add_json_case("CHEM", "build/certs/h12_chain_12e12o.cert.json", _read_bytes(chem_p))

    qua_p = NATURE_ROOT / "QUA" / "pqc" / "build" / "ftqc_codesign.json"
    add_json_case("QUA", "pqc/build/ftqc_codesign.json", _read_bytes(qua_p))

    math_files = sorted((NATURE_ROOT / "MATH" / "build" / "replay1").glob("*.json"))
    add_json_case("MATH", f"{len(math_files)} build/replay1/*.json", _concat_json_dir(math_files))

    ele_p = NATURE_ROOT / "ELE" / "build" / "certs" / "chordal_case118_ieee.elecert.json"
    add_json_case("ELE", "build/certs/chordal_case118_ieee.elecert.json", _read_bytes(ele_p))

    econ_files = sorted((NATURE_ROOT / "ECON" / "benchmarks" / "actuary").glob("*.json"))
    add_json_case("ECON", f"{len(econ_files)} benchmarks/actuary/*.json", _concat_json_dir(econ_files))

    sound_files = sorted((NATURE_ROOT / "SOUND" / "benchmarks" / "contracts").glob("*.json"))
    add_json_case("SOUND", f"{len(sound_files)} benchmarks/contracts/*.json", _concat_json_dir(sound_files))

    cell_p = NATURE_ROOT / "CELL" / "build" / "cell_gate.fir2"
    cell_raw = _read_bytes(cell_p)
    cell_law = _HDR_BINH.pack(MAGIC_BINH, cell_raw[:4], len(cell_raw))
    cell_res = cell_raw[4:]
    cases.append(
        ("CELL", "build/cell_gate.fir2", cell_raw, cell_law, cell_res, eval_law_mdl(cell_raw, cell_law, cell_res))
    )

    orbit_p = NATURE_ROOT / "ORBIT" / "data" / "orbit_snapshot.json"
    add_json_case("ORBIT", "data/orbit_snapshot.json", _read_bytes(orbit_p))

    grid_p = NATURE_ROOT / "GRID" / "data" / "grid_snapshot.json"
    add_json_case("GRID", "data/grid_snapshot.json", _read_bytes(grid_p))

    robo_p = NATURE_ROOT / "ROBO" / "build" / "mkt_robo_wormhole_results.json"
    add_json_case("ROBO", "build/mkt_robo_wormhole_results.json", _read_bytes(robo_p))

    lfsr_raw = _gen_lfsr23(0x5ACE1, 65536)
    lfsr_law = _HDR_LFSR.pack(MAGIC_LFSR, 0x5ACE1, 65536)
    lfsr_res = b"\x00" * 65536
    cases.append(
        (
            "INFO",
            "64KiB LFSR-23 stream",
            lfsr_raw,
            lfsr_law,
            lfsr_res,
            eval_law_mdl(lfsr_raw, lfsr_law, lfsr_res),
        )
    )

    return cases


def run_12_repo_audit() -> list[dict[str, Any]]:
    """Run physical Kt, lossless SHA-256 roundtrip, law MDL, and overfit control across 12 repos."""
    results: list[dict[str, Any]] = []
    cases = collect_domain_artifacts()
    with tempfile.TemporaryDirectory(prefix="fleet_mdl_") as tmp:
        tmp_dir = Path(tmp)
        for domain, desc, raw_data, law_spec, residual, law_eval in cases:
            art_p = tmp_dir / f"{domain}.bin"
            with art_p.open("wb") as fh:
                fh.write(raw_data)

            kt = eval_kt(art_p, no_alg=False)
            decoded = decode_domain_artifact(law_spec, residual)
            roundtrip_ok = _sha256_bytes(decoded) == _sha256_bytes(raw_data)

            # Memorized lookup control: store raw artifact inside the "law"
            overfit_law = struct.pack("<4sI", b"MEMO", len(raw_data)) + raw_data
            overfit_eval = eval_law_mdl(raw_data, overfit_law, b"\x00" * min(len(raw_data), 1024))

            classification = (
                "VERIFIED_LAW" if law_eval["net_gain_bytes"] > 0 else "ALREADY_CAPTURED_BY_REF_MACHINE"
            )

            results.append(
                {
                    "domain": domain,
                    "artifact": desc,
                    "raw_bytes": kt["raw_bytes"],
                    "payload_bytes": kt["payload_bytes"],
                    "bpb": round(8.0 * kt["payload_bytes"] / max(1, kt["raw_bytes"]), 3),
                    "hutter_total_bytes": kt["hutter_total_bytes"],
                    "levin_kt_bits": kt["levin_kt_bits"],
                    "decode_ms": round(kt["decode_ns"] / 1e6, 2),
                    "sha256_exact": kt["sha256_exact"],
                    "roundtrip_sha256_ok": roundtrip_ok,
                    "beats_gerrymandered_kt": kt["beats_gerrymandered"],
                    "classification": classification,
                    "law_mdl": law_eval,
                    "overfit_rejected": overfit_eval["verdict"] == "GERRYMANDERED_OVERFIT",
                }
            )
    return results


def _run_codec_edge_tests() -> None:
    """Verify bit-exact LSCH4 & LFSR roundtrip on adversarial edge cases."""
    samples = [
        b"{}",
        b"[]",
        b'{"empty":"","esc":"a\\nb\\"c\\\\d\\u0000e","arr":[{},{},[],true,false,null]}',
        b'{\n  "rows": [\n    {\n      "x": 1.0,\n      "s": ""\n    },\n    {\n      "x": 2.50,\n      "s": "ok"\n    }\n  ]\n}\n',
        b'{\n  "a": [1, 2, 3],\n  "b": [  ],\n  "c": {  }\n}',
    ]
    for raw in samples:
        for mo in (2, 4, 9999):
            law, res = encode_json_schema(raw, min_occ=mo)
            dec = decode_domain_artifact(law, res)
            assert _sha256_bytes(dec) == _sha256_bytes(raw), f"Edge roundtrip failed for {raw!r}"

    # Noisy LFSR-23 roundtrip
    sig = _gen_lfsr23(0x12345, 512)
    noise = bytearray(512)
    noise[7] = 0xA5
    noise[255] = 0x3C
    obs = bytes(sig[i] ^ noise[i] for i in range(512))
    law = _HDR_LFSR.pack(MAGIC_LFSR, 0x12345, 512)
    assert _sha256_bytes(decode_domain_artifact(law, bytes(noise))) == _sha256_bytes(obs)


def run_selftest() -> dict[str, Any]:
    """Run full Suite A, Suite B, and adversarial codec roundtrip assertions."""
    _run_codec_edge_tests()
    disc = run_discover_audit() if DISCOVER_BIN.is_file() else None
    repos = run_12_repo_audit()

    if disc is not None:
        assert disc["worlds_count"] >= 8
        null_worlds = [w for w in disc["worlds"] if "Random Walk" in w["world"]]
        assert null_worlds and null_worlds[0]["verdict"] == "PROPERLY_REJECTED_NO_LAW"

        ds = disc["dump_streams_64k"]
        assert ds["raw_time_kt"]["sha256_exact"] is True
        assert ds["folded_quotient_kt"]["sha256_exact"] is True
        assert ds["quotient_law_mdl"]["verdict"] == "VERIFIED_LAW"
        assert ds["quotient_law_mdl"]["net_gain_bytes"] > 0

    assert len(repos) == 12
    assert all(r["sha256_exact"] for r in repos)
    assert all(r["roundtrip_sha256_ok"] for r in repos)
    assert all(r["overfit_rejected"] for r in repos)

    by_dom = {r["domain"]: r for r in repos}
    assert by_dom["INFO"]["classification"] == "ALREADY_CAPTURED_BY_REF_MACHINE"
    assert by_dom["CELL"]["classification"] == "ALREADY_CAPTURED_BY_REF_MACHINE"

    verified = [r["domain"] for r in repos if r["classification"] == "VERIFIED_LAW"]
    ref_captured = [r["domain"] for r in repos if r["classification"] == "ALREADY_CAPTURED_BY_REF_MACHINE"]
    assert len(verified) >= 5, f"Expected >=5 VERIFIED_LAW domains, got {verified}"

    return {
        "schema": "info.theory_fleet_audit.v1",
        "all_ok": True,
        "summary": {
            "discover_worlds": disc["worlds_count"] if disc is not None else 0,
            "discover_overfit_alerts": disc["overfit_alerts"] if disc is not None else 0,
            "repos_count": len(repos),
            "roundtrip_sha256_ok_count": sum(1 for r in repos if r["roundtrip_sha256_ok"]),
            "kt_sha256_exact_count": sum(1 for r in repos if r["sha256_exact"]),
            "overfit_rejected_count": sum(1 for r in repos if r["overfit_rejected"]),
            "verified_laws": verified,
            "already_captured_by_ref_machine": ref_captured,
        },
        "discover_audit": disc,
        "domain_repos": repos,
    }


def _print_human_report(report: dict[str, Any]) -> None:
    disc = report["discover_audit"]
    repos = report["domain_repos"]

    if disc is not None:
        print("=== SUITE A: DISCOVER UNIVERSAL LAW ANTI-OVERFITTING AUDIT ===")
        for w in disc["worlds"]:
            b = w["best_law"]
            if b:
                print(
                    f"{w['world']:36s} | {w['verdict']:28s} | best={b['kind']:10s} "
                    f"raw={b['raw_bits']:6.1f}b -> law({b['law_spec_bits']}b)+res({b['res_bits']}b)={b['total_bits']}b "
                    f"gain={b['net_gain_bits']:+.1f}b"
                )
            else:
                print(f"{w['world']:36s} | {w['verdict']:28s} | base={w['base_bits']:6.1f}b (no candidate accepted)")

        ds = disc["dump_streams_64k"]
        print(
            f"dump-streams (8192 B): raw_payload={ds['raw_time_kt']['payload_bytes']}B "
            f"folded_payload={ds['folded_quotient_kt']['payload_bytes']}B "
            f"law_mdl={ds['quotient_law_mdl']['verdict']} net_gain={ds['quotient_law_mdl']['net_gain_bytes']:+d}B"
        )

    print("\n=== SUITE B: 12 THEORETICAL REPOS PHYSICAL KT & LOSSLESS LAW-MDL AUDIT ===")
    for r in repos:
        lm = r["law_mdl"]
        print(
            f"{r['domain']:6s} | raw={r['raw_bytes']:7d}B | inf={r['payload_bytes']:6d}B ({r['bpb']:5.3f} bpb) | "
            f"Kt={r['levin_kt_bits']:8d}b | kt_sha={r['sha256_exact']} rt_sha={r['roundtrip_sha256_ok']} | "
            f"class={r['classification']:31s} (rawC={lm['c_raw_bytes']}B -> law={lm['l_law_bytes']}B+resC={lm['c_res_bytes']}B, gain={lm['net_gain_bytes']:+d}B) | "
            f"overfit_rej={r['overfit_rejected']}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Physical-Cost Levin Kt & Lossless Law-MDL Fleet Audit across Discover and 12 nature repos"
    )
    parser.add_argument("--selftest", action="store_true", help="Run full Suite A + Suite B assertions")
    parser.add_argument("--json", action="store_true", help="Emit full JSON report to stdout")
    parser.add_argument("--out-json", type=Path, help="Optional path to write JSON report")
    args = parser.parse_args(argv)

    if args.selftest:
        report = run_selftest()
    else:
        disc = run_discover_audit() if DISCOVER_BIN.is_file() else None
        repos = run_12_repo_audit()
        report = {
            "schema": "info.theory_fleet_audit.v1",
            "all_ok": all(r["roundtrip_sha256_ok"] and r["sha256_exact"] and r["overfit_rejected"] for r in repos),
            "discover_audit": disc,
            "domain_repos": repos,
        }

    if args.out_json is not None:
        with args.out_json.open("w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=2)

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        _print_human_report(report)
        if args.selftest:
            s = report["summary"]
            print(
                f"\n[SELFTEST PASS] roundtrip_sha256_ok={s['roundtrip_sha256_ok_count']}/{s['repos_count']} "
                f"kt_sha256_exact={s['kt_sha256_exact_count']}/{s['repos_count']} "
                f"overfit_rejected={s['overfit_rejected_count']}/{s['repos_count']} "
                f"verified_laws={len(s['verified_laws'])} ref_captured={len(s['already_captured_by_ref_machine'])}"
            )

    return 0 if report.get("all_ok") else 1


if __name__ == "__main__":
    raise SystemExit(main())
