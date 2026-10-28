#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=================================================================="
echo "1/3: Auditing Repository for Unproved Obligations or Extra Axioms"
echo "=================================================================="

if grep -rnE '\b(Admitted|Axiom|Parameter)\b' "$ROOT_DIR/rocq/"*.v; then
  echo "ERROR: Found Admitted/Axiom/Parameter in rocq/*.v"
  exit 1
else
  echo "[PASS] Zero Admitted, Axiom, or Parameter declarations in rocq/*.v"
fi

if grep -rnE '\b(new_axiom|mk_thm|CHEAT_TAC)\b' "$ROOT_DIR/hol-light/"*.ml; then
  echo "ERROR: Found new_axiom/mk_thm/CHEAT_TAC in hol-light/*.ml"
  exit 1
else
  echo "[PASS] Zero new_axiom, mk_thm, or CHEAT_TAC calls in hol-light/*.ml"
fi

echo ""
echo "=================================================================="
echo "2/3: Verifying Rocq (Coq 9.3.0) Port & Executable Test Suite"
echo "=================================================================="
"$ROOT_DIR/rocq/verify.sh"

echo ""
echo "=================================================================="
echo "3/3: Verifying HOL Light Port & Executable Test Suite"
echo "=================================================================="
"$ROOT_DIR/hol-light/verify.sh"

echo ""
echo "=================================================================="
echo "ALL ROCQ & HOL LIGHT PROOFS AND EXECUTABLE TESTS VERIFIED"
echo "=================================================================="
