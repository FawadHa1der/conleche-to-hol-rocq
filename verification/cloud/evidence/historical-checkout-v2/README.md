# Eight additional historical parts in the Cloud sparse checkout

The local [rules](rules.txt) retain the [previous exclusions](../historical-checkout-v1/README.md)
and skip five pieces of the native con-leche build and three pieces of an
earlier failed HOL audit. The [verifier](verify.py) compared working files
with the pinned and current Git objects. It reconstructed the two hashes
from all 409,924,118 bytes before and after the transition. Both manifests
remain available. No files were removed from Git. The [reference scan](references.log)
covered Cloud Python controls, current compiler metadata and the staged
history result. It cannot exclude every historical reader.

Run `python3 -B verification/cloud/evidence/historical-checkout-v2/verify.py --sparse`
to check the additional selection. This is local to this workspace.

With no proof, storage or other Git operations active, restore the eight
parts before inspecting either archive. Allow at least 410 MB plus
filesystem overhead. Run from the repository root with clean tracked files.

```sh
set -eu
d=verification/cloud/evidence
git sparse-checkout set --no-cone --no-sparse-index --stdin < "$d/historical-checkout-v1/rules.txt"
python3 -B "$d/historical-checkout-v2/verify.py"
python3 -B "$d/historical-checkout-v1/verify.py" --sparse
```

For full checkout audits, allow room for all 148 files and run
`git sparse-checkout disable`. The earlier selection accounts for
4,838,752,464 bytes. Confirm that Git reports no tracked differences.

Storage only. `full_port_complete=false`.
