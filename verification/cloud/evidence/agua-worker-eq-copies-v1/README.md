# Storage for three closed worker diagnostics

The only recovery source is the live
[7,186-module worker-call audit](../agua-worker-call-audit-v1/README.md).
Keep it and all actual compiler origins and original objects intact. The
[manifest](manifest.json) pins the [worker guard](../../rocq_worker_guard_copies.py),
the exact roster and all relevant archive summaries, source plan checks,
driver exits and compiler origin checks. Its SHA-256 is
`6275f7e7d560df64f2ec44b7743f80cbe57771b1120e1ceff904b8d01b1b4a61`.

| Failed compiler trial | Recorded reuses | Direct inputs retained | Other imports retained | Eligible |
|---|---:|---:|---:|---:|
| [ROM Eq v1](../x64-rom-eq-return-v1/README.md) | 1,669 | 105 | 10 | 1,554 |
| [ROM Eq v2](../x64-rom-eq-return-v2/README.md) | 1,674 | 41 | 21 | 1,612 |
| [List stores v1](../agua-worker-list-stores-v1/README.md) | 6,052 | 88 | 12 | 5,952 |
| Total | 9,395 | 234 | 43 | 9,118 |

The [tool](../../rocq_worker_eq_copies.py) checks every trial against
its pinned archive and every reused marker against its recorded parent.
The [successful ROM Eq selection](../x64-rom-eq-return-v3/README.md)
must stay live. Planning and retirement of ROM Eq copies verify its
full working tree. The other selection uses only archived evidence
from entry v5 and the kernel audit. The tool never opens later list
store trials. No diagnostic is a source of kernel or correspondence
credit.

All 9 fresh compiler outputs, source files, failed proof logs, command
inputs and outputs, markers and controls remain in place. Each selected
object must match its source and object hashes in the audited receipt and
the exact bytes of the live audited object. The [tests](../../test_rocq_worker_eq_copies.py)
verify the roster against published archives and exercise interruption,
recovery, refusal of modified inputs and lock contention on temporary data.

## Plan and retire

Work from the repository root with proof jobs, storage tools and historical
readers idle. First confirm all active compiler requests have moved on
from the three target directories. The tool takes both proof and recovery
locks. Commit the reviewed tool and manifest before generating the plan.
Use a fresh output path. Stop on any error.

```sh
tool=verification/cloud/rocq_worker_eq_copies.py
d=verification/cloud/evidence/agua-worker-eq-copies-v1
( set -C && python3 -B "$tool" plan > "$d/plan.json" )
sha256sum "$d/plan.json"
```

Review the roster against the table, including names and total logical
bytes. Commit the exact plan and record its independently reviewed
SHA-256 here. Use this digest for the dry run, application and second
dry run. Check that the second dry run reports zero further changes.

```sh
p='<reviewed plan SHA-256>'
python3 -B "$tool" retire --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p" --apply
python3 -B "$tool" retire --sha256 "$p"
```

## Restore

Restore before whole-tree inspection, historical origin checks, direct
reuse or re-archiving, and after an interrupted storage operation. Retain
the pinned publications, plan and digest, surviving trial files, base
archive and live worker-call audit. Allow enough space and inodes for
missing objects. Use the same `tool` and `p`. Recovery only needs the
selected working trees and the original audit live.

```sh
python3 -B "$tool" restore --sha256 "$p"
python3 -B "$tool" restore --sha256 "$p" --apply
python3 -B "$tool" restore --sha256 "$p"
```

Append `--only x64-rom-eq-return-v1`, `--only x64-rom-eq-return-v2` or
`--only agua-worker-list-stores-v1` to each command for a single trial.
Recovery creates independent regular files without replacing existing
paths. It restores original bytes, sizes, modes and nanosecond modification
times including the trial directory mtime. Inode identity and access
and change times are outside the archive format. Never regenerate the
plan from a sparse trial or waive a changed digest.

`proof_acceptance=false`, `full_port_complete=false`.

All [nine tests](tests.log) passed. The live plan excludes every
original command input and output. The [successful successor](../agua-worker-list-stores-v2/README.md)
is the current worker selection.

## Reviewed selection

The [worker index](plan.json) has SHA-256
`9e0e45cae60c339d5fb009e7743633c666a6bf99b66f2a294628a38f52072017`.
The live comparison identified 9,118 duplicate objects
with 682,602,849 logical bytes. The roster and hashes were checked before
retirement. Each entry is a single object basename.

| Trial | Eligible objects |
|---|---:|
| [agua-worker-list-stores-v1](../agua-worker-list-stores-v1/README.md) | 5,952 |
| [x64-rom-eq-return-v1](../x64-rom-eq-return-v1/README.md) | 1,554 |
| [x64-rom-eq-return-v2](../x64-rom-eq-return-v2/README.md) | 1,612 |

`proof_acceptance=false`, `full_port_complete=false`.

## Result

The [applied operation](retired.json) matched the [dry run](before.json).
All [post-operation checks](checked.json) passed with zero changes
remaining. Retain the live worker-call audit. Restore before full
historical review, use as a direct compiler origin or re-archiving.

```sh
python3 -B verification/cloud/rocq_worker_eq_copies.py restore --sha256 9e0e45cae60c339d5fb009e7743633c666a6bf99b66f2a294628a38f52072017 --apply
```
