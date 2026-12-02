#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOFS_ONLY=false
case "${1:-}" in
  --proofs-only) PROOFS_ONLY=true ;;
  "") ;;
  *) echo "Usage: $0 [--proofs-only]" >&2; exit 64 ;;
esac
if [ "$#" -gt 1 ]; then
  echo "Usage: $0 [--proofs-only]" >&2
  exit 64
fi

echo "Module proof replay does not establish upstream fidelity."
echo "Known open obligations are recorded in verification/STATUS.md."

echo "=================================================================="
echo "1/5: Auditing Repository for Unproved Obligations or Extra Axioms"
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
echo "2/5: Checking Rocq Foundations, Complete Frontend & Test Suite"
echo "=================================================================="
"$ROOT_DIR/rocq/verify.sh"

echo ""
echo "=================================================================="
echo "3/5: Checking HOL Light Modules, Replacement Foundations & Tests"
echo "=================================================================="
"$ROOT_DIR/hol-light/verify.sh"

echo ""
echo "=================================================================="
echo "4/5: Checking Existing ConAgua Abstract Machine & Tests"
echo "=================================================================="
"$ROOT_DIR/con-agua-hol-light/verify.sh"

echo ""
echo "=================================================================="
echo "5/5: Checking Concrete x64 Components and Complete Upstream Artifact"
echo "=================================================================="
"$ROOT_DIR/verification/x64/verify.sh"

echo ""
echo "=================================================================="
echo "ALL CONFIGURED MODULE PROOFS AND TESTS REPLAYED"
echo "=================================================================="
echo "Full upstream fidelity and end-to-end verification remain UNPROVED."
if [ "$PROOFS_ONLY" = false ]; then
  echo "FAIL: parser/checker, inductive/quotient semantics, and actual x64 refinement gaps remain."
  echo "The replacement foundation is connected in both HOL Light and Rocq."
  echo "See verification/STATUS.md. Use --proofs-only for module replay only."
  exit 2
fi
