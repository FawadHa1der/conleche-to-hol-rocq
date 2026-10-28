#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BREW_ENV="/tmp/brew_env"
if [ ! -d "$BREW_ENV" ] && [ -d "$HOME/local/brew_prefix" ]; then
  BREW_ENV="$HOME/local/brew_prefix"
fi
export PATH="$BREW_ENV/bin:/opt/homebrew/bin:$PATH"
if [ -d "$BREW_ENV/lib/ocaml/coq" ]; then
  export ROCQLIB="${ROCQLIB:-$BREW_ENV/lib/ocaml/coq}"
  export COQLIB="${COQLIB:-$BREW_ENV/lib/ocaml/coq}"
  export OCAMLLIB="${OCAMLLIB:-$BREW_ENV/opt/ocaml/lib/ocaml}"
  export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-$BREW_ENV/opt/ocaml/lib/ocaml/stublibs:$BREW_ENV/lib/ocaml/stublibs:$BREW_ENV/lib/ocaml/zarith}"
  if [ ! -f "/tmp/findlib.conf" ]; then
    cat << EOF > /tmp/findlib.conf
path="$BREW_ENV/lib/ocaml:$BREW_ENV/opt/ocaml/lib/ocaml"
destdir="$BREW_ENV/lib/ocaml"
EOF
  fi
  export OCAMLFIND_CONF="${OCAMLFIND_CONF:-/tmp/findlib.conf}"
fi

cd "$SCRIPT_DIR"
echo "Compiling Rocq (Coq) port of ConLeche and executable test suite..."
coqc -R . ConLeche SetTheory.v
coqc -R . ConLeche Syntax.v
coqc -R . ConLeche Denotes.v
coqc -R . ConLeche Semantics.v
coqc -R . ConLeche Kernel.v
coqc -R . ConLeche Frontend.v
coqc -R . ConLeche MainTheorem.v
coqc -R . ConLeche Tests.v

echo "Running standalone kernel verifier coqchk..."
coqchk -o -R . ConLeche ConLeche.MainTheorem ConLeche.Tests
