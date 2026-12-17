# Recovering staged copies from older Agua compiler trials

Generation 2 covers 11 failed [startup runs](../agua-startup-copies-v1/README.md)
and 16 failed [branch runs](../agua-branch-copies-v1/README.md). The
reviewed startup and branch archive catalogs pin the original archives.
The second generation checks the exact 27 selected digests and all 24
publication records against their own pinned set and Git. Four runs
share the [early retry comparison](../rocq-retry-archive-v1/summary.json).
The successful ninth run in that comparison is excluded.

Only copies of previously compiled sources used for dependency reports
are eligible. Every selected source must match its successful reuse
marker. The [tool](../../rocq_staged_sources.py) checks the entire
non-object tree and every recorded command. Direct compiler inputs,
compiler outputs, original source files, coqdep reports, archived
evidence and controls remain intact. The 7,186-library audit, all its
direct origins, the nstr-entry runs, both Main trials and the 45
[generation 1 trials](../rocq-staged-sources-v1/README.md) are outside
this selection. Existing generation 1 commands are unchanged.

## Procedure

Use only while proof jobs, driver checks and historical inspections
are idle. From the repository root, write a fresh plan once, review
the names and totals, commit the plan and record its digest. Keep the
digest fixed for every subsequent command. Verification will fail if
the worktree or committed base, retry archives or publications differ.
The receipt and archive metadata indicate 78,025 reused source copies.
Use the verified plan to determine the actual eligible count and size.

```sh
set -euo pipefail
set -C
tool=verification/cloud/rocq_staged_sources.py
out=verification/cloud/evidence/rocq-staged-sources-v2
python3 -B "$tool" plan --generation 2 > "$out/plan.json"
sha256sum "$out/plan.json"
```

After pinning and committing the plan, set `digest` to its reviewed
SHA-256. The first invocation below is a dry run. Check the proposed
file counts and free space before applying changes. Add `--only BUILD`
for any single trial. After interruption restore the affected trial
before resuming retirement. Only restoration may repair a changed root
timestamp. Recovery preserves source bytes, modes and modification times
in nanoseconds. It does not preserve inode numbers, ctime or atime.

```sh
python3 -B "$tool" retire --generation 2 --sha256 "$digest"
python3 -B "$tool" retire --generation 2 --sha256 "$digest" --apply
python3 -B "$tool" restore --generation 2 --sha256 "$digest" --apply
```

Restore the staged sources **first** before inspecting original coqdep
inputs, any historical build, or an entire compiler lineage involving
these paths. Restore all generation 2 sources for the relevant batch
before using the batch-wide object restoration commands in the startup
or branch instructions. Restore any shared object cache first as
required by the [cache procedure](../rocq-cold-cache-v1/README.md).

`proof_acceptance=false`, `full_port_complete=false`.

## Reviewed plan

All [66 tests](tests.log) passed. The [independent check](review.py)
confirmed the [plan](plan.json) against the archived counts and
publication records. It found [78,025 matches](review.log) over
1,107,983,102 logical bytes. Use this digest for generation 2.

```sh
digest=98cdc6ab22a076fdd892b69ebf5d1aec59ba8da50dd239f4500730b0dcc965c5
```

## Applied on the Cloud instance

The [dry run](before.json) and [actual changes](retired.json) agreed
on all 27 directories and 78,025 copies. The [second scan](checked.json)
found zero pending changes. Available filesystem space increased by
1,254,027,264 bytes between the [initial](space-before.log) and
[checked](space-checked.log) samples. The full restoration procedure
above is required before an original staged-source inspection.
