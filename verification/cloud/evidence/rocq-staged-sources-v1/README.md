# Recovering staged sources in closed compiler trials

The [storage tool](../../rocq_staged_sources.py) selects nine pinned
retry manifests covering 45 failed compiler-only trials. Each archive,
manifest and base is checked against Git and its SHA-256 digest. Both the
published retry record and the full original command history have to
match. Every eligible file must be a staged source for a reused compiler
success. The two coqdep reports read these copies. All direct compiler
inputs and outputs, successful original sources, object files, controls
and logs stay in place. The current kernel run and its five direct
origins are excluded.

The [61 fixture tests](tests.log) include an exact round trip without
live object caches or a source checkout, loss of an intermediate file,
different metadata, a concurrent writer, conflicting locks, failed
rename and insufficient recovery space. These tests made no changes
to proof directories.

## Operating procedure

Run only when proof commands, historical readers, object recovery and
driver checks are idle. The job lock alone cannot exclude an inspector
between commands. Plan once from complete staged source trees, review
the roster and totals, commit the plan and record its SHA-256. Keep
the original Git archives. Recheck free inodes and disk space before
restoring. A dry run is the default for both actions.

```sh
tool=verification/cloud/rocq_staged_sources.py
python3 -B "$tool" plan
python3 -B "$tool" retire --sha256 "$digest"
python3 -B "$tool" retire --sha256 "$digest" --apply
python3 -B "$tool" restore --sha256 "$digest" --apply
```

For a single build add `--only BUILD` to retire or restore.
Restore the sources **first** before inspecting a historical tree,
rechecking coqdep inputs, restoring object copies, selecting an origin
or rechecking a dependent trial's original live paths. Following an
interruption run restore to completion. Only restore may repair root
directory timestamps. The recovery check covers the original bytes,
modes and nanosecond modification times. Inode numbers, access and
change times are outside the archive format.

`proof_acceptance=false`, `full_port_complete=false`.

## Live selection

The [plan](plan.json) revalidated 45 closed trials against their
pinned archives. The [roster check](review.sh) matched 168,070
staged copies and 2,066,652,349 logical bytes to the published
reuse counts. Each trial failed or reached a resource limit.
The [current build](../agua-worker-call-audit-v1/README.md) and all
five direct origins are outside this roster. Pin the plan with

```sh
digest=f166955996697b86b344080d99886acd02a54440f91f13200c5cb7095680833e
```

## Applied and verified

The [dry run](before.json) matched the [applied operation](retired.json).
Before applying the full plan, [retirement](trial-retire.json) and
[restoration](trial-restore.json) on x64-rom-reader-v1 reproduced all
758 files and 12,166,478 bytes. The [next restore inspection](trial-check.json)
had no remaining work. Each build passed a complete post-operation
comparison. The [second retirement inspection](checked.json) found
zero remaining copies across all 45 directories. Free space increased
from [7,652,478,976](space-before.log) to [10,039,406,592 bytes](space-checked.log).
Filesystem allocation differs from the sum of logical file sizes.

For a historical inspection, restore staged sources before the object
caches. Use the matching trial name from the plan in place of BUILD.

```sh
python3 -B verification/cloud/rocq_staged_sources.py restore \
  --sha256 f166955996697b86b344080d99886acd02a54440f91f13200c5cb7095680833e \
  --only BUILD --apply
```
