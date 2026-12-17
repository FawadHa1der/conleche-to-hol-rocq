# Worker guard copy storage, second batch

Scope is storage only. Both acceptance flags stay false. The retained compiler
selection is the successful 4,065-module entry v5. Its recursive kernel check
is outside this procedure.

| Trial | Reused | New | Failed | Blocked | Action |
|---|---:|---:|---:|---:|---|
| v1 | 4,025 | 17 | 5 | 18 | Read committed archive only |
| v2 | 4,042 | 9 | 2 | 12 | Review duplicate copies |
| v3 | 4,051 | 5 | 3 | 6 | Review duplicate copies |
| v4 | 4,056 | 6 | 1 | 2 | Review duplicate copies |
| v5 | 4,062 | 3 | 0 | 0 | Keep live, verify all objects |

The [manifest](manifest.json) pins the five published archive summaries,
driver exits, origin checks and the four retry plan summaries. Each archive
summary pins the compressed retry and base. The tool checks the plan and
source pins against the archived bytes. Each retry must have the immediately
preceding trial as sole origin. Each copied marker must match that origin’s
marker digest, source, object, dependency hashes and original compiler
receipt reference. v1 itself must have the 7,186-module worker-call audit as
sole origin. Every one of those initial 4,025 imports must survive through v5.
The checked v5 working tree must cover each selected pair of hashes.

Only those original imported objects can be removed from v2 through v4.
Every compiled original and every input and output named in a local command
stay live, including all staged sources. The recovery root remains
`agua-worker-call-audit-v1`. Keep it and its five own origins intact. Keep
v5 live too. Only its compiler selection is used here, independently of
the recovery root.

## Plan and review

Work at repository root. Do not run concurrently with a proof job, storage
operation or historical reader. Check that none of v2 through v4 is still
an active compiler origin. Confirm the reviewed sidecar hashes using
`sha256sum` on the files named by the manifest under each trial’s evidence
directory. The archive SHA-256 values in the superseded roster are the
`archive_sha256` fields from v2, v3 and v4. Commit the manifest, reviewed
tool and synthetic tests before planning. Use a fresh output path.

```sh
d=verification/cloud/evidence/agua-worker-guard-copies-v2
tool=verification/cloud/rocq_worker_guard_copies.py
m=f2ad91d20683849628d14024f8ef24972005756ba311d1d82dc6ae6965c511ee
( set -C && python3 -B "$tool" plan --manifest-sha256 "$m" > "$d/plan.json" )
sha256sum "$d/plan.json"
```

Stop on any failure. Check the candidate roster for each of the three
trials and the total logical bytes. Each row binds the SHA-256, mode, mtime
in nanoseconds and size. Commit the exact plan and record the independently
reviewed digest here. Use it in place of the placeholder below. The first
command checks all candidates without changing them, the second applies
the operation, and the last must report zero changes. Record each result.

```sh
p=5eb8032c1eb2a13bfc20c840b18678cd19453c8a2494881bab16da98ddf3d556
python3 -B "$tool" retire --manifest-sha256 "$m" --sha256 "$p"
python3 -B "$tool" retire --manifest-sha256 "$m" --sha256 "$p" --apply
python3 -B "$tool" retire --manifest-sha256 "$m" --sha256 "$p"
```

## Recovery

Restore a trial before whole-tree inspection, reuse as an origin or
re-archiving. Follow the same steps after an interrupted operation. Keep
the surviving target files, live worker-call audit, committed plan and
manifest, v4 base archive and published v1 through v4 retries and sidecars.
Recovery uses only the selected working trees, audit and committed files.
It does not depend on the later selection being online. Reserve space and
inodes for the reported missing files. Use the same `tool`, `m` and `p`.

```sh
python3 -B "$tool" restore --manifest-sha256 "$m" --sha256 "$p"
python3 -B "$tool" restore --manifest-sha256 "$m" --sha256 "$p" --apply
python3 -B "$tool" restore --manifest-sha256 "$m" --sha256 "$p"
```

Append `--only agua-worker-nstr-entry-v3` to all three commands to restore
just v3, substituting v2 or v4 as needed. Recovery creates independent files
without overwriting surviving objects and verifies directory mtime and file
metadata. Inodes, access times and change times are outside the archive
contract. Use the [first batch](../agua-worker-guard-copies-v1/README.md)
and its original pins to restore v1 independently. For a new retirement
under the first batch or a full new plan there, restore v2 first because
it acts as that batch’s verified successor. Never mix the two plan digests
or regenerate a plan from a sparse trial.

## Pinned selection

All [62 tests](tests.log) passed. The [independent review](review.py)
recomputed the eligible sets against every original command record.
The [result](review.log) covers 11,737 copies and 1,099,904,959
logical bytes. The [published pins](pins.log) and [plan](plan.json)
refer to the same superseded trials and later compiler origin.

`proof_acceptance=false`, `full_port_complete=false`.

## Applied recovery index

[Preflight](before.json) and [application](retired.json) agreed on all
three trials. The [post-check](checked.json) found zero remaining
changes. Free space increased by 1,123,729,408 bytes from the
[initial](space-before.log) to the [checked](space-checked.log)
sample. The original working trees require restoration as described
above before live inspection. The evidence archives are unchanged.
