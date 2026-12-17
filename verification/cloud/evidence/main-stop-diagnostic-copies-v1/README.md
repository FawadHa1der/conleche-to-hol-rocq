# Main diagnostic object recovery

This operation is limited to two superseded compile-only working trees.
The [Main acquired v4 kernel audit](../main-stop-acquired-v4/README.md)
remains the live recovery source. Keep the entire audit, acquired v1,
cleanup v9 and all kernel and original compiler inputs and outputs intact.
Acquired v1 is also required by both
[older recovery commands](../main-stop-acquired-copies-v1/README.md).

| Trial | Eligible objects | Logical bytes | Retained in the trial |
|---|---:|---:|---|
| [Reachable v1](../main-stop-reachable-v1/README.md) | 1,708 | 518,706,176 | 35 compiler inputs and the only new output |
| [Race v1](../main-stop-race-v1/README.md) | 1,723 | 453,729,226 | 18 inputs to the refused command and one copy from outside the kernel closure |
| Total | 3,431 | 972,435,402 | All staged sources, controls and evidence |

The [tool](../../rocq_main_safe_copies.py) checks the three archive
digests and their committed blobs, driver and terminal records, trial
commands and dependencies, and every copied marker against its immediate
predecessor and original compiler receipt reference. The Race command
was refused at admission and receives no proof credit. Each candidate
must match the exact source and object input of the independent
1,743-module kernel check. The [tests](../../test_rocq_main_safe_copies.py)
verify counts against the pinned archives and byte totals against the
published acquired v2 recovery index. Actual operation also checks the
full working audit against its own archive and kernel receipt. It never
targets a kernel run or the recovery parents used by the previous indexes.

## Procedure

Keep proof tasks, storage tools, historical readers and origin checks
idle. Confirm neither diagnostic is an active compiler origin. The tool
takes both proof and recovery locks. Run from the repository root and
write to a fresh output path. Stop on any error.

```sh
d=verification/cloud/evidence/main-stop-diagnostic-copies-v1
tool=verification/cloud/rocq_main_safe_copies.py
( set -C && python3 -B "$tool" plan > "$d/index.json" )
sha256sum "$d/index.json"
```

Review counts, paths and metadata against the table. Commit the exact
index and record the independently reviewed digest here. Use that digest
for the dry run, application and second dry run. Check that the last
command reports zero further changes.

```sh
p='<reviewed index SHA-256>'
python3 -B "$tool" retire --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p" --apply
python3 -B "$tool" retire --sha256 "$p"
```

## Recovery

Restore before reusing either trial as a direct origin, checking the
complete historical lineage or re-archiving. Also restore after any
interrupted operation. Preserve the live audit, surviving target files,
committed index, publications and their exact hashes. Allow sufficient
free space and inodes. Use the same tool and digest as above.

```sh
python3 -B "$tool" restore --sha256 "$p"
python3 -B "$tool" restore --sha256 "$p" --apply
python3 -B "$tool" restore --sha256 "$p"
```

Append `--only main-stop-race-v1` or `--only main-stop-reachable-v1` to
each command to restore a single trial independently of the other
working tree. Both historical archives are still checked. The utility
creates independent files, refuses existing paths and restores original
bytes, sizes, modes and nanosecond mtimes, including directory mtime.
The index excludes inode numbers, access times and change times. Do not
regenerate the index from a sparse directory or waive a changed digest.

`proof_acceptance=false`, `full_port_complete=false`.

## Live comparison

The [index](index.json) has SHA-256
`7bd5b52413b12e54a9bd0fd76012b21fc81fda91d180a8b9d7ad57bf9f7bde5d`.
Both counts and both byte totals match the table above. Each entry
is a single object basename. The protected inputs and the two
nonmatching outputs remain outside the plan. No retirement or proof
credit follows from this comparison.

## Result

The [dry run](before.json) and the [applied change](retired.json)
agree on 3,431 duplicates. The [second dry run](checked.json)
found zero remaining. Free space rose from [7,172,976,640](space-before.log)
to [8,151,597,056 bytes](space-checked.log). Use the digest above
to restore either trial before a full historical inspection.
