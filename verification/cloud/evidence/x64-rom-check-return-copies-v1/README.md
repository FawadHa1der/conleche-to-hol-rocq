# Return diagnostics duplicate recovery

The proposed selection covers only the five superseded failures
`x64-rom-check-return-v1` through `v5`. Keep both complete compiler
origins and their receipts, the [paired v8 build](../x64-rom-pair-report-v8/README.md)
and the [return v6 build](../x64-rom-check-return-v6/README.md).
This operation grants no proof credit. The return theorem still assumes
the reader inputs, setup and reserved-return trace. Kernel and end-to-end
verification remain separate.

## Read-only estimate

| Failed return build | Selected copies | Logical bytes | Allocated bytes |
| --- | ---: | ---: | ---: |
| v1 | 1,531 | 121,798,835 | 124,899,328 |
| v2 | 1,499 | 125,260,106 | 128,286,720 |
| v3 | 1,522 | 126,346,152 | 129,421,312 |
| v4 | 1,599 | 130,161,714 | 133,394,432 |
| v5 | 1,635 | 132,370,851 | 135,671,808 |
| Total | 7,786 | 635,937,658 | 651,673,600 |

The allocation estimate uses 512 bytes per block reported by stat.
Actual free space can differ. The preview inspected the working files
read-only before publication. It created no recovery plan on disk.
Its predicted plan is 975,258 bytes with SHA-256
`6ccb0525f0a9499566541ecb2dea27d9a1ae22aa7b1cc9db29cabf5db5aea22c`.
Recompute and review the locked plan before retirement.

## What stays available

The [tool](../../rocq_return_copies.py) follows each successful marker
from the reviewed pair v7 archive through paired v8 and return v1–6.
It checks every retry archive, associated output archive digest,
compiler selection, direct predecessor, original receipt and toolchain.
Only unneeded local copies of reused `.vo` files qualify. They must match
the same source and object in the [worker-call audit](../agua-worker-call-audit-v1/README.md)
and the retained return v6. Each live candidate is compared byte for
byte with the audit object.

Keep all staged sources, direct command inputs and outputs, failure
evidence, controls, logs, archives, receipts and original compiler
outputs. Keep the 301 otherwise unused copies without exact audit
matches. No candidate appeared among the direct command inputs or
outputs of any of the seven builds in the read-only check.

Before and after retirement the tool revalidates both retained working
trees and recomputes their original receipt and input inventories.
The [return origin](../x64-rom-check-return-v6/check-origins.log)
checks 1,787 compiles across 24,452 files and the
[paired origin](../x64-rom-pair-report-v8/check-origins.log) checks
1,702 across 22,855 files. Every candidate is excluded from both
inventories. Each of the [four closed reports](../x64-rom-check-return-v6/coverage.json)
is checked against its original compiler receipt and timed log,
including the two inherited reports. The tests and compiler-origin
inspections invoke no proof tools.

Older diagnostic inventories describe the full historical trees.
Restore a target before re-archiving, inspecting that entire tree,
or using it as a compiler origin. The recovery index records SHA-256,
mode, nanosecond mtime, size and user/group. Only independent regular
single-link files without xattrs qualify. Recovery restores fresh
independent inodes without overwriting existing files, plus the root
mtime. Inode identity, ctime, atime and physical allocation can change.

## Publication and operation

The [manifest](manifest.json) has SHA-256
`338203a32438d6c5041296aec873c104a59007f514afb5c212b9fd6c66874acf`.
Review and commit the manifest, tool and [tests](../../test_rocq_return_copies.py)
before planning. Run from the repository root. Confirm v1–5 are
superseded and inactive. Use the same idle window as the paired recovery
for live planning, retirement and restoration. The proof and storage
locks are advisory.

```sh
set -euo pipefail
set -C
tool=verification/cloud/rocq_return_copies.py
folder=verification/cloud/evidence/x64-rom-check-return-copies-v1
python3 -B verification/cloud/test_rocq_return_copies.py -v
sha256sum "$folder/manifest.json"
python3 -B "$tool" plan > "$folder/plan.json"
sha256sum "$folder/plan.json"
```

Review and commit the exact locked plan. Confirm its digest and inspect
the proposed changes in `before.json` before applying. Stop on any
discrepancy. The application should match the dry run, followed by zero
remaining changes on the second dry run.

```sh
p=6ccb0525f0a9499566541ecb2dea27d9a1ae22aa7b1cc9db29cabf5db5aea22c
python3 -B "$tool" retire --sha256 "$p" > "$folder/before.json"
python3 -B "$tool" retire --sha256 "$p" --apply > "$folder/retired.json"
python3 -B "$tool" retire --sha256 "$p" > "$folder/checked.json"
```

## Recovery

Keep the audit donor, the target working directories, reviewed plan,
and all committed publications. The restore path can run without either
retained working tree or any unselected sibling. Allow enough space and
inodes. Restore after any interruption. For a single target append e.g.
`--only x64-rom-check-return-v2` to each restore command.

```sh
python3 -B "$tool" restore --sha256 "$p"
python3 -B "$tool" restore --sha256 "$p" --apply
python3 -B "$tool" restore --sha256 "$p"
```

`proof_acceptance=false`, `full_port_complete=false`.
