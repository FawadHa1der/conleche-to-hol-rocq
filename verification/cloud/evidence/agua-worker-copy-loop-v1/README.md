# Recover sort key widths from producers or existing rows

Extend the [worker diagnostic](../agua-worker-copy-prep-v3/README.md).
Classify the six call sites of intern_sort. In particular a reverse
fold that visits no arguments uses an earlier sort row in the same
heap. The prefix invariant supplies the width in this case.
The new endpoint retains explicit obligations on successful
successor and imax producers and the matching lp_go memo slots.

The [plan](retry-plan.json) rehashes all 3,849 sources and reparses
4 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,845 verified reuses, 0 new successes,
1 direct failures and 3 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 7,742 files and the [origin check](check-origins.log) verified
3,845 successful compiles across 48,785 files.

The classification proof reached the zero-iteration pi case and
stopped on a reused local name. Three dependent files were blocked.
No new kernel credit is claimed. `full_port_complete=false`.
