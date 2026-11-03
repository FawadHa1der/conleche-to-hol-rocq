#!/usr/bin/env bash
set -euo pipefail
TASK_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
TASK_BUILD="$(mktemp -d)"
trap 'rm -rf "$TASK_BUILD"' EXIT
TASK_MODULES=(X64Words X64 X64Parse X64Proofs X64Memory X64MemoryFrames X64Layout X64Abi X64CompilerBin AguaL AguaLFuel AguaLCompilerLeaf AguaLCompilerFuel AguaLCompilerCmp AguaLCompilerLoad AguaLCompilerStore AguaLTests)
for module in "${TASK_MODULES[@]}"; do
  cp "$TASK_ROOT/rocq/$module.v" "$TASK_BUILD/$module.v"
done
cd "$TASK_BUILD"
for module in "${TASK_MODULES[@]}"; do
  coqc -R . ConLeche "$module.v"
done
coqchk -o -R . ConLeche ConLeche.X64Memory ConLeche.X64CompilerBin ConLeche.X64Abi ConLeche.AguaLFuel ConLeche.AguaLCompilerLeaf ConLeche.AguaLCompilerFuel ConLeche.AguaLCompilerCmp ConLeche.AguaLCompilerLoad ConLeche.AguaLCompilerStore ConLeche.X64MemoryFrames ConLeche.AguaLTests
echo 'Concrete x64 and staged L components checked; no artifact replay was requested by this command.'
