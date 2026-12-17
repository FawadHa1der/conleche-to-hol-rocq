# Give tactic bindings fresh names and specialize the loop invariant

Reuse the verified successes of [v2](../agua-worker-rules-audit-v2/README.md).
Avoid collisions between introduction patterns, imported definitions and
local variables. Apply the local invariant to the executed loop body with
its actual fuel and states. The [independent plan comparison](comparison.json)
retains 6,345 sources, the smaller import sets, all 24 targets and all
618 assumption queries.

The [plan](retry-plan.json) rehashes all 6,345 sources and reparses
6 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 6,302 verified reuses, 22 new successes,
4 direct failures and 17 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 12,915 files and the [origin check](check-origins.log) verified
6,324 successful compiles across 78,564 files.

The five earlier failures now pass except for ScratchDigits, where
the new proof still needs a named output state. Three additional
errors concern the pool index, the qualified call constructor and the
level promotion constructor. All 618 queries remain in the plan.
No grouped result is claimed while their dependencies are blocked.

No new kernel credit is claimed. `full_port_complete=false`.
