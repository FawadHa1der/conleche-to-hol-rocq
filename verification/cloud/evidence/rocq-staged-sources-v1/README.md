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
