# Historical checkout for the Linux proof workspace

The local checkout omits 550 historical archives in addition to the
[previous 148 paths](../historical-checkout-v2/README.md). Their full
bytes and Git modes stay in Git. The local change applies to this
checkout alone. A fresh clone still contains the complete evidence.

The [selection](manifest.json) binds every path to the Git object ID,
byte count and SHA-256. The [selector](selection.py) checked the twelve
HOL predecessors through 1128 and omitted unbound candidates. The
[verifier](verify.py) checks the published digests, old and current
trees, index, precise rule coverage, and all selected blobs. The
[active checks](overlap.log) found no direct overlap with the latest
worker or x64 selection or either recent presize audit. They do not
establish eligibility for future readers. The [before](live.json)
and [after](sparse.json) records cover the transition.
Free space grew by 2,657,042,432 bytes, measured [before](before.log) and
[after](after.log). No proof credit is associated with this change.

## Verify or recover

Run from the repository root with all proof, storage and Git work idle.
Use a clean tracked tree. Keep the pinned manifest and [rules](rules.txt).

```bash
set -eu
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
d=verification/cloud/evidence/historical-checkout-v3
pin=540e613f1838f73787b056998726e35edeb50b9df378080df002dc7afcda36b5
check=("$py" -B "$d/verify.py" --manifest "$d/manifest.json" --sha256 "$pin")
"${check[@]}" --sparse
```

Before an affected historical audit or recovery operation, restore its
archives. For full rollback to v2 allow at least 2,655,882,418 bytes plus
filesystem overhead and any space the subsequent work requires.

```bash
git sparse-checkout set --no-cone --no-sparse-index --stdin < "$d/../historical-checkout-v2/rules.txt"
"${check[@]}"
```

The final check requires the original HOL predecessor working records.
To restore individual files instead, pass one `--restore-path` per
literal path from the manifest to `--rules`, saving the result outside
the repository. Keep all earlier exceptions. Apply that file with the
same Git command, then verify with `--sparse --rules-file` and the same
exceptions. Each visible file is compared with its original raw Git
blob. Inode, timestamps and full POSIX mode may differ after checkout.
Keep prior layers' instructions for earlier historical paths. If a
transition fails, inspect the actual index and working tree and preserve
any local changes before reconciling with the last verified rules.

`proof_acceptance=false`, `full_port_complete=false`.
