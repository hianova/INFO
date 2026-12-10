#!/usr/bin/env bash
set -euo pipefail

INFO_HOME="${INFO_HOME:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)}"
C_BIN="${INFO_HOME}/build/info"

print_help() {
    cat <<'EOF'
INFO — Algorithmic Information Theory & Structural MDL Audit CLI

High-Level Ecosystem & Code Audit (Python):
  info audit <dir...> [opts]        Structural MDL cross-repo/intra-repo redundancy audit
  info history [opts]               Git history ΔMDL & artifact drift audit
  info sabotage [opts]              45-mutant single-fault Ring-0 integrity check
  info distill [opts]               Lean proof distillation & MDL benchmark
  info physical-kt [opts]           Physical-cost Levin Kt & Law-MDL evaluator
  info infp-bench [opts]            Fleet-wide .infp v2 Proof-DAG transport benchmark

Fast Pure-GPR Ring-0 Core (C17):
  info selftest                     Run 19-suite built-in Ring-0 & cert self-tests
  info eval-bpb <in> [--no-alg]     Measure algorithmic bits-per-byte (bpb)
  info ncd <file_a> <file_b>        Raw Normalized Compression Distance
  info alpha-ncd <a> <b> [--lang c|lean|py|raw|expr]
                                    α-canonicalized structural similarity
  info eval-mdl-group [opts] <f1>.. Joint sequence MDL compression delta
  info causal-mdl <x> <y>           Causal MDL algorithmic directional test
  info compress / decompress        Ring-0 compressor & decompressor
  info hunt <mode> [opts]           Search algorithmic blindspots / CTW / Delsarte gaps
EOF
}

if [[ $# -eq 0 ]]; then
    print_help >&2
    exit 1
fi

case "${1}" in
    -h|--help|help)
        print_help
        exit 0
        ;;
    audit)
        shift
        if [[ $# -eq 0 ]]; then
            set -- "--roots" "."
        else
            has_roots=0
            roots=()
            rest=()
            expect_val=0
            for arg in "$@"; do
                if [[ "$expect_val" -eq 1 ]]; then
                    rest+=("$arg")
                    expect_val=0
                    continue
                fi
                case "$arg" in
                    --roots)
                        has_roots=1
                        rest+=("$arg")
                        ;;
                    --out-md|--out-json|--top-pairs|--top-funcs|--max-ncd-eval|--max-func-eval)
                        rest+=("$arg")
                        expect_val=1
                        ;;
                    -h|--help)
                        exec python3 "${INFO_HOME}/tools/info_ecosystem_audit.py" --help
                        ;;
                    -*)
                        rest+=("$arg")
                        ;;
                    *)
                        if [[ "$has_roots" -eq 1 ]]; then
                            rest+=("$arg")
                        else
                            roots+=("$arg")
                        fi
                        ;;
                esac
            done
            if [[ "$has_roots" -eq 0 && ${#roots[@]} -gt 0 ]]; then
                if [[ ${#rest[@]} -gt 0 ]]; then
                    set -- "--roots" "${roots[@]}" "${rest[@]}"
                else
                    set -- "--roots" "${roots[@]}"
                fi
            fi
        fi
        exec python3 "${INFO_HOME}/tools/info_ecosystem_audit.py" "$@"
        ;;
    history)
        shift
        exec python3 "${INFO_HOME}/tools/info_history_audit.py" "$@"
        ;;
    sabotage)
        shift
        exec python3 "${INFO_HOME}/tools/info_sabotage_check.py" "$@"
        ;;
    distill)
        shift
        exec python3 "${INFO_HOME}/tools/info_lean_distill.py" "$@"
        ;;
    physical-kt)
        shift
        exec python3 "${INFO_HOME}/tools/info_physical_kt.py" "$@"
        ;;
    infp-bench)
        shift
        exec python3 "${INFO_HOME}/experiments/infp_transport_bench.py" "$@"
        ;;
    *)
        if [[ ! -x "$C_BIN" ]]; then
            echo "ERROR: ${C_BIN} not found; run 'make -C ${INFO_HOME} all'" >&2
            exit 1
        fi
        exec "$C_BIN" "$@"
        ;;
esac
