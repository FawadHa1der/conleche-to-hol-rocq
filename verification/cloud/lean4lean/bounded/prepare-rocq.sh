#!/usr/bin/env bash
# Isolate the Debian amd64 packages used by the research replay. No
# installation, privilege change, global library path or network access.
set -euo pipefail
if [[ $# != 2 || $(uname -m) != x86_64 ]]; then
    echo 'usage on Linux amd64: bash prepare-rocq.sh PACKAGE_DIR NEW_DIRECTORY' >&2
    exit 2
fi
manifest=$(realpath "$(dirname "$0")/packages.sha256")
packages=$(realpath "$1")
dest=$(realpath -m "$2")
if [[ ! $dest =~ ^/[a-zA-Z0-9_./+-]+$ ]]; then
    echo 'Use a simple path without spaces or shell metacharacters.' >&2
    exit 2
fi
umask 077
mkdir -- "$dest"
mkdir "$dest"/{bin,root,input}
while read -r digest name; do
    cp -- "$packages/$name" "$dest/input/$name"
done < "$manifest"
(
    cd "$dest/input"
    sha256sum --strict -c "$manifest"
    while read -r digest name; do
        dpkg-deb -x "$name" "$dest/root"
    done < "$manifest"
)
usr=$dest/root/usr
runtime=$usr/lib/x86_64-linux-gnu/ocaml/5.5.2/rocq-runtime
mv "$usr/bin/rocqchk" "$usr/bin/rocqchk.native"
mv "$runtime/rocqworker" "$runtime/rocqworker.native"
printf 'path="%s"\n' "$usr/lib/x86_64-linux-gnu/ocaml/5.5.2" > "$dest/find.conf"
cat > "$dest/env" <<ENV
export R=$usr
export LIB=\$R/lib/x86_64-linux-gnu
export OCAMLPATH=\$LIB/ocaml/5.5.2
export COQLIB=\$OCAMLPATH/coq ROCQLIB=\$OCAMLPATH/coq ROCQRUNTIMELIB=\$OCAMLPATH/rocq-runtime
export OCAMLFIND_CONF=$dest/find.conf
export PATH=$dest/bin:\$R/bin:\$PATH
ENV
write_launcher() {
    printf '%s\n' '#!/bin/bash' 'exec "$LIB/ld-linux-x86-64.so.2" --library-path "$LIB" "'"$2"'" "$@"' > "$1"
    chmod 700 "$1"
}
write_launcher "$dest/bin/rocq" '$R/bin/rocq'
write_launcher "$usr/bin/rocqchk" '$R/bin/rocqchk.native'
write_launcher "$runtime/rocqworker" '$ROCQRUNTIMELIB/rocqworker.native'
(
    cd "$dest"
    source ./env
    mkdir smoke
    cd smoke
    rocq --version
    printf '%s\n' 'From Stdlib Require Import Lia. Goal 1 < 3. Proof. lia. Qed.' > Smoke.v
    rocq compile -q -Q . SmokeTest Smoke.v
    rocq check -o -Q . SmokeTest SmokeTest.Smoke > smoke.log 2>&1
    grep 'Modules were successfully checked' smoke.log
)
printf 'Activate in a separate shell with source %s/env\n' "$dest"
