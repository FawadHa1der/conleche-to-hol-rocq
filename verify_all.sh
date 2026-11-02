#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=================================================================="
echo "1/4: Auditing Repository for Unproved Obligations or Extra Axioms"
echo "=================================================================="

if grep -rnE '\b(Admitted|Axiom|Parameter)\b' "$ROOT_DIR/rocq/"*.v; then
  echo "ERROR: Found Admitted/Axiom/Parameter in rocq/*.v"
  exit 1
else
  echo "[PASS] Zero Admitted, Axiom, or Parameter declarations in rocq/*.v"
fi

if grep -rnE '\b(new_axiom|mk_thm|CHEAT_TAC)\b' "$ROOT_DIR/hol-light/"*.ml "$ROOT_DIR/con-agua-hol-light/"*.ml; then
  echo "ERROR: Found new_axiom/mk_thm/CHEAT_TAC in hol-light/*.ml or con-agua-hol-light/*.ml"
  exit 1
else
  echo "[PASS] Zero new_axiom, mk_thm, or CHEAT_TAC calls in hol-light/*.ml and con-agua-hol-light/*.ml"
fi

echo ""
echo "=================================================================="
echo "2/4: Verifying Rocq (Coq 9.3.0) Port & Executable Test Suite"
echo "=================================================================="
"$ROOT_DIR/rocq/verify.sh"

echo ""
echo "=================================================================="
echo "3/4: Verifying HOL Light ConLeche Port & Executable Test Suite"
echo "=================================================================="
"$ROOT_DIR/hol-light/verify.sh"

echo ""
echo "=================================================================="
echo "4/4: Verifying HOL Light ConAgua (x64 Assembly) Port & Test Suite"
echo "=================================================================="
"$ROOT_DIR/con-agua-hol-light/verify.sh"

echo ""
echo "=================================================================="
echo "ALL ROCQ, HOL LIGHT CONLECHE & CONAGUA PROOFS AND TESTS VERIFIED"
echo "=================================================================="
