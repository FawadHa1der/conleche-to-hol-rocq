#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
cp Arrows.v experiment.mjs "$build/"
cd "$build"
sha256sum Arrows.v experiment.mjs
node --version
node experiment.mjs
coqc -v
coqc -q Arrows.v
coqchk -silent -o Arrows
echo 'Standalone fragment only. proof_acceptance=false full_port_complete=false'
