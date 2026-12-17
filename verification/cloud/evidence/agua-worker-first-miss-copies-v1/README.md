# Recovery of unused copies in the first two reader trials

Use [the pinned tool](../../rocq_first_miss_copies.py) at repository root
on an idle machine, with the [manifest](manifest.json) and [plan](plan.json)
from this revision. The 180-root [presize audit](../agua-worker-presize-audit-v3/README.md)
is the recovery source. Keep that tree, the third reader trial, the
archives and all original compiler outputs intact. The plan excludes
command inputs, outputs, subsequent changes and files outside the two
failed compile-only selections. All historical failures retain their
original status.

The single-trial [retirement](trial-retire.json) and [restoration](trial-restore.json)
covered 6,381 objects and 417,711,969 bytes. Both [checked trees](trial-checked.json)
needed zero further repairs. The [two-trial pass](retired.json)
selected 12,968 objects with 868,677,378 logical bytes. The [restore
preview](preview.json) agreed with the [dry run](dry.json). Free space
grew by 895,070,208 bytes between [start](space-start.log) and [finish](space-end.log).
Fresh checks of [v3](origin-v3.log) and [v4](origin-v4.log) matched both
published compiler reviews byte for byte.

Restore before reviewing the original working trees or using v1 or v2
as direct compiler origins. Allow at least the measured space, filesystem
overhead and 12,968 inodes. Keep all required archive paths materialized.
Use the tool and evidence files at this revision, including the plan pin.

```bash
set -eu
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
tool=verification/cloud/rocq_first_miss_copies.py
pin=acdce0bc94394eff84390e2897c01a7236642c9dbf6ba04e3edcf6ad92634be2
"$py" -B "$tool" restore --sha256 "$pin"
"$py" -B "$tool" restore --sha256 "$pin" --apply
"$py" -B "$tool" restore --sha256 "$pin"
```

Require zero final changes and repairs. Repeat the original
`--check-origins` checks for both v1 and v2 and compare to the published
results. Restoring verified bytes, modes and timestamps creates new
inodes and ctimes. No new proof checks are claimed here.
`proof_acceptance=false`, `full_port_complete=false`.
