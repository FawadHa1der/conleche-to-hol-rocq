# Combine the recursor repair with the pin selection

The [initial plan](../agua-worker-pins-build-v1/README.md) extended
the capacity selection by seven modules. This attempt also applies
the one [diagnostic edit](../agua-worker-recursor-focus-v1/README.md).
Run the pinned Python with `-B` on [compare.py](compare.py) from
the project root. The [check](comparison.json) compares a replan
with an independent full traversal of all 6,688 modules, retains
all 59 targets and checks the 174-target joint projection. The
[original file](initial/AguaLPendingRuleRecursor.v.txt) and the
edited file have identical statements and queries.

The compiler must check all origins from the [capacity run](../agua-worker-capacity-build-v1/README.md)
and both dependency reports. Its 6,680 previously successful modules
include all seven numeric capacity additions. This combines the
retry and the successor while retaining the same required coverage.
The [source preview](reports-preview.json) accounts for 1,605 names
and 324 files in 15 assumption commands. It confers no proof credit.

`proof_acceptance=false`, `full_port_complete=false`.
