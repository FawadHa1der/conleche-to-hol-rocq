# Paired ROM compiler duplicate recovery

The retained [paired v7 selection](../x64-rom-pair-report-v7/README.md)
still has a timeout in X64RomVectorTail and ten blocked modules, including
both reports. The [origin check](../x64-rom-pair-report-v7/check-origins.log)
records 1,691 successful compiler results across 22,750 files. Each
preceding paired trial passed on its entire set of successful compiles to
its immediate successor. This procedure requires every success to remain
live in v7. It grants no kernel or correspondence credit.

The first six failed diagnostics are the entire target roster. Each candidate
must be a reused object outside every local command input and expected
output, including unsuccessful compiles and timeouts. Its live bytes and
source hash must match the worker-call audit. Eligibility is pinned by
the complete map of object basenames to kernel input digests.

| Failed paired report | Eligible imports | Known logical bytes |
|---|---:|---:|
| v1 | 1,522 | 114,035,396 |
| v2 | 1,584 | 130,952,895 |
| v3 | 1,608 | 131,574,029 |
| v4 | 1,629 | 132,084,096 |
| v5 | 1,596 | 130,238,043 |
| v6 | 1,632 | 132,930,720 |
| Total | 9,571 | 771,815,179 |

These estimates use published driver logs, source plans, the kernel
receipt and earlier Eq and guard indexes. The prior indexes lack sizes for
17 of the selected objects. Only a live plan establishes all file
sizes. Allocated space can differ from logical bytes.

## Evidence and recovery boundary

The [tool](../../rocq_pair_copies.py) checks the retry archives back through ROM Eq and
entry v5, including direct marker and original receipt references,
all 1,691 successful v7 compiles, both assumption report
sources, and the original worker-call audit. It checks the retained
compiler's live original receipts and every direct input again before and
after retirement, using the read-only origin inspector. No original
compiler output, source, receipt, log, marker, control, archive, or
command input may be removed. The only donor is the live [worker-call
audit](../agua-worker-call-audit-v1/README.md). Keep that entire audit, the original receipt trees and inputs,
all publications and the pinned plan.

The index records each file's SHA-256, mode, modification time in
nanoseconds and size, plus the effective user and group. Only regular,
independently owned single-link files without xattrs qualify. Recovery
uses a fresh inode, a no-replace rename on the same filesystem, and
restores the root modification time. Access time, change time, inode
identity and physical allocation are outside the archival metadata.
Restore a historical target before checking the whole historical tree,
re-archiving, or using it as a direct compiler origin.

## Plan, retire and verify

The [manifest](manifest.json) has SHA-256
`bf9a4587066fa667186215ce594bd2a9b5d2e943efa68196ef739809112b8c28`.
Review it before use. Publish the manifest, tool and [tests](../../test_rocq_pair_copies.py)
before planning. The tests use synthetic files and published text records
only.

Run from the repository root. Confirm that v1–6 are no longer active
compiler origins. Pause every proof job, storage operation and historical
reader throughout planning, dry runs, application and verification.
Both locks are advisory. Keep distinct outputs for inspection.

```sh
set -euo pipefail
set -C
python3 -B verification/cloud/test_rocq_pair_copies.py
tool=verification/cloud/rocq_pair_copies.py
folder=verification/cloud/evidence/x64-rom-pair-copies-v1
python3 -B "$tool" plan > "$folder/plan.json"
sha256sum "$folder/plan.json"
```

Review and commit the exact plan before continuing. Set `p` to its
reviewed SHA-256. Verify every proposed change and the dry-run byte count
before applying. Confirm zero further changes on the second dry run.

```sh
python3 -B "$tool" retire --sha256 "$p" > "$folder/before.json"
python3 -B "$tool" retire --sha256 "$p" --apply > "$folder/retired.json"
python3 -B "$tool" retire --sha256 "$p" > "$folder/checked.json"
```

Restore after any interruption. Recovery needs the surviving selected
working directories and worker-call audit plus the original publications.
It does not need the retained successor or sibling working directories
live. Allow enough space and inodes. Optionally append
`--only x64-rom-pair-report-v2` to each command to restore v2 alone.

```sh
python3 -B "$tool" restore --sha256 "$p"
python3 -B "$tool" restore --sha256 "$p" --apply
python3 -B "$tool" restore --sha256 "$p"
```

`proof_acceptance=false`, `full_port_complete=false`.

## Reviewed plan

Use `39652b470390d0bc7c4c569c2d6972c03257c7b8b90100e7164cefbabd542590` for `p`.
The [live plan](plan.json) verified 9,571 copies totaling
772,265,079 logical bytes. The selection is disjoint from every
local command input and output in v1 through v8 and from the
eighth run's compiler origin hash inventory. Keep the full v7
origin for the [focused trial](../x64-rom-tail-focus-v1/README.md)
and the [successful v8 build](../x64-rom-pair-report-v8/README.md).

The [dry run](before.json) and [application](retired.json) agree.
The [repeat check](checked.json) verified the retained compiles and
found zero remaining changes in all six trials.
