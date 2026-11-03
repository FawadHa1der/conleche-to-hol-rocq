#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# ---------------------------------------------------------------------------
# 1. Toolchain Discovery (Standard PATH / opam first, local brew_env fallback)
# ---------------------------------------------------------------------------
if ! command -v coqc >/dev/null 2>&1 || ! command -v coqchk >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1 && opam env >/dev/null 2>&1; then
    eval "$(opam env)"
  fi
fi

LOCAL_PREFIX="$HOME/local"
if [ ! -d "$LOCAL_PREFIX/brew_prefix" ] && [ -d "$HOME/.gemini/users/user1/local/brew_prefix" ]; then
  LOCAL_PREFIX="$HOME/.gemini/users/user1/local"
fi
BREW_ENV="/tmp/brew_env"
if [ ! -d "$BREW_ENV" ] && [ -d "$LOCAL_PREFIX/brew_prefix" ]; then
  BREW_ENV="$LOCAL_PREFIX/brew_prefix"
fi

if [ -d "$BREW_ENV/bin" ]; then
  export PATH="$BREW_ENV/bin:/opt/homebrew/bin:$PATH"
fi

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

if ! command -v coqc >/dev/null 2>&1 || ! command -v coqchk >/dev/null 2>&1; then
  echo "ERROR: 'coqc' and/or 'coqchk' not found on PATH." >&2
  echo "Install Rocq / Coq (>= 8.18 / 9.x) via opam or Homebrew:" >&2
  echo "  opam install coq" >&2
  exit 1
fi

BUILD_DIR="$(mktemp -d)"
trap 'rm -rf "$BUILD_DIR"' EXIT
cp "$SCRIPT_DIR/"*.v "$BUILD_DIR/"
cd "$BUILD_DIR"
echo "Compiling Rocq (Coq) port of ConLeche and executable test suite..."
coqc -R . ConLeche Primitive.v
coqc -R . ConLeche SetTheory.v
coqc -R . ConLeche CoreBridge.v
coqc -R . ConLeche Omega.v
coqc -R . ConLeche Quotient.v
coqc -R . ConLeche Syntax.v
coqc -R . ConLeche Denotes.v
coqc -R . ConLeche Semantics.v
coqc -R . ConLeche Kernel.v
coqc -R . ConLeche Frontend.v
coqc -R . ConLeche MainTheorem.v
coqc -R . ConLeche CoreMainTheorem.v
coqc -R . ConLeche Tests.v

echo "Running standalone kernel verifier coqchk..."
coqchk -o -R . ConLeche ConLeche.Omega ConLeche.Quotient ConLeche.CoreMainTheorem ConLeche.Tests
