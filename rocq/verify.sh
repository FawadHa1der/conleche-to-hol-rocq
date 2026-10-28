#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="/tmp/brew_env/bin:/opt/homebrew/bin:$PATH"
if [ -d "/tmp/brew_env/lib/ocaml/coq" ]; then
  export ROCQLIB="${ROCQLIB:-/tmp/brew_env/lib/ocaml/coq}"
  export COQLIB="${COQLIB:-/tmp/brew_env/lib/ocaml/coq}"
  export OCAMLLIB="${OCAMLLIB:-/tmp/brew_env/opt/ocaml/lib/ocaml}"
  export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-/tmp/brew_env/opt/ocaml/lib/ocaml/stublibs:/tmp/brew_env/lib/ocaml/stublibs:/tmp/brew_env/lib/ocaml/zarith}"
  if [ ! -f "/tmp/findlib.conf" ]; then
    cat << 'EOF' > /tmp/findlib.conf
path="/tmp/brew_env/lib/ocaml:/tmp/brew_env/opt/ocaml/lib/ocaml"
destdir="/tmp/brew_env/lib/ocaml"
EOF
  fi
  export OCAMLFIND_CONF="${OCAMLFIND_CONF:-/tmp/findlib.conf}"
fi

cd "$SCRIPT_DIR"
echo "Compiling Rocq (Coq) port of ConLeche..."
coqc -R . ConLeche SetTheory.v
coqc -R . ConLeche Syntax.v
coqc -R . ConLeche Denotes.v
coqc -R . ConLeche Semantics.v
coqc -R . ConLeche Kernel.v
coqc -R . ConLeche Frontend.v
coqc -R . ConLeche MainTheorem.v

echo "Running standalone kernel verifier coqchk..."
coqchk -o -R . ConLeche ConLeche.MainTheorem
