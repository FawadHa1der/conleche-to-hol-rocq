#!/usr/bin/env bash
set -euo pipefail
TASK_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
TASK_BUILD="$(mktemp -d)"
trap 'rm -rf "$TASK_BUILD"' EXIT
TASK_MODULES=(X64Words X64 X64Parse X64Proofs X64Memory X64MemoryFrames X64MemoryOwnership X64MemoryPacked X64Layout X64Abi X64CompilerBin X64Hoare X64Ownership X64Frames AguaL AguaLFuel AguaLCompilerLeaf AguaLCompilerFuel AguaLCompilerCmp AguaLCompilerLoad AguaLCompilerStore AguaLCompilerCompose AguaLTemps AguaLCompilerBool AguaLOperands AguaLCompilerDirect AguaLCompilerShift AguaLCompilerSimple AguaLCompileExpr AguaLLeafObservation AguaLCompilerObserved AguaLExprInputs AguaLArithmetic AguaLCompilerCompare AguaLScalar AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLReadRefinement AguaLTier AguaLRomRead AguaLBlockRead AguaLExprFacts AguaLExprContract AguaLReadTriples AguaLExprReads AguaLExprBinary AguaLTierIndex AguaLExprTierReads AguaLExprTierLength AguaLExprCorrect X64RegFrame AguaLGenPrimitive AguaLGen AguaLCompileCond AguaLGenObserve AguaLGenLea AguaLGenContract AguaLGenAlu AguaLGenMulhi AguaLGenBin AguaLGenCompare AguaLGenScalar AguaLTests)
for module in "${TASK_MODULES[@]}"; do
  cp "$TASK_ROOT/rocq/$module.v" "$TASK_BUILD/$module.v"
done
cd "$TASK_BUILD"
for module in "${TASK_MODULES[@]}"; do
  coqc -R . ConLeche "$module.v"
done
coqchk -o -R . ConLeche ConLeche.X64Memory ConLeche.X64CompilerBin ConLeche.X64Abi ConLeche.AguaLFuel ConLeche.AguaLCompilerLeaf ConLeche.AguaLCompilerFuel ConLeche.AguaLCompilerCmp ConLeche.AguaLCompilerLoad ConLeche.AguaLCompilerStore ConLeche.X64MemoryFrames ConLeche.X64MemoryPacked ConLeche.X64Hoare ConLeche.X64Frames ConLeche.AguaLCompilerCompose ConLeche.AguaLTemps ConLeche.AguaLCompilerBool ConLeche.AguaLOperands ConLeche.AguaLCompilerDirect ConLeche.AguaLCompilerShift ConLeche.AguaLCompilerSimple ConLeche.AguaLCompileExpr ConLeche.X64MemoryOwnership ConLeche.X64Ownership ConLeche.AguaLLeafObservation ConLeche.AguaLCompilerObserved ConLeche.AguaLExprInputs ConLeche.AguaLArithmetic ConLeche.AguaLCompilerCompare ConLeche.AguaLScalar ConLeche.AguaLCompilerRead ConLeche.AguaLArrayMemory ConLeche.AguaLHeapView ConLeche.AguaLReadRefinement ConLeche.AguaLTier ConLeche.AguaLRomRead ConLeche.AguaLBlockRead ConLeche.AguaLExprFacts ConLeche.AguaLExprContract ConLeche.AguaLReadTriples ConLeche.AguaLExprReads ConLeche.AguaLExprBinary ConLeche.AguaLTierIndex ConLeche.AguaLExprTierReads ConLeche.AguaLExprTierLength ConLeche.AguaLExprCorrect ConLeche.X64RegFrame ConLeche.AguaLGenPrimitive ConLeche.AguaLGen ConLeche.AguaLCompileCond ConLeche.AguaLGenObserve ConLeche.AguaLGenLea ConLeche.AguaLGenContract ConLeche.AguaLGenAlu ConLeche.AguaLGenMulhi ConLeche.AguaLGenBin ConLeche.AguaLGenCompare ConLeche.AguaLGenScalar ConLeche.AguaLTests
echo 'Concrete x64 and staged L components checked; no artifact replay was requested by this command.'
