#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
cp Arrows.v Exact.v "$build/"
cd "$build"
unset COQPATH ROCQPATH
sha256sum Arrows.v Exact.v
coqc -v
for src in Arrows.v Exact.v
do
  echo "Compiling $src and querying assumptions"
  coqc -q "$src"
done
echo 'Recursive kernel check of Exact'
coqchk -silent -o Exact
echo 'Standalone fragment only. proof_acceptance=false full_port_complete=false'
