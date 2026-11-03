#!/usr/bin/env bash
set -euo pipefail
TASK_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
TASK_BUILD="$(mktemp -d)"
trap 'rm -rf "$TASK_BUILD"' EXIT
for module in X64Words X64 X64Parse X64Proofs X64Memory X64MemoryFrames X64Layout X64Abi X64CompilerBin AguaL AguaLFuel AguaLCompilerLeaf AguaLCompilerFuel AguaLCompilerCmp AguaLCompilerLoad AguaLCompilerStore AguaLTests; do
  cp "$TASK_ROOT/rocq/$module.v" "$TASK_BUILD/$module.v"
done
python3 "$TASK_ROOT/verification/x64/embed_artifact.py" "$TASK_BUILD"
cd "$TASK_BUILD"
for module in X64Words X64 X64Parse X64Proofs X64Memory X64MemoryFrames X64Layout X64Abi X64CompilerBin AguaL AguaLFuel AguaLCompilerLeaf AguaLCompilerFuel AguaLCompilerCmp AguaLCompilerLoad AguaLCompilerStore AguaLTests; do
  coqc -R . ConLeche "$module.v"
done
for source in X64Artifact[0-9]*.v; do
  echo "Checking all source lines in $source"
  coqc -R . ConLeche "$source"
done
coqc -R . ConLeche X64Artifact.v
coqc -R . ConLeche X64ArtifactAbi.v
coqchk -silent -o -R . ConLeche ConLeche.X64MemoryFrames ConLeche.X64CompilerBin ConLeche.AguaLFuel ConLeche.AguaLCompilerLeaf ConLeche.AguaLCompilerFuel ConLeche.AguaLCompilerCmp ConLeche.AguaLCompilerLoad ConLeche.AguaLCompilerStore ConLeche.AguaLTests ConLeche.X64ArtifactAbi
echo 'Complete checker.s parsing and concrete instruction semantics checked.'
echo 'Staged-checker/compiler correctness and the final machine verdict are separate open obligations.'
