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
