# Retry the complete worker selection with smaller local imports

Use the [v1 results](../agua-worker-rules-audit-v1/README.md) as the
compiler origin. Return to the ordinary 300-second compiler budget.
The checked program computation in PiCode timed out at the shorter
trial limit and is retried unchanged.

The [comparison](comparison.json) checks all 6,345 modules, 24 targets,
86,784 imports and 618 queries against v1 and the [import cost study](../agua-worker-import-cost-v1/README.md).
The three import edits match the proposed source digests. Other changes
are inside proof bodies or fresh tactic binders. Preserve the actual
store from local 4 in intern_reserved_pins, initialize call locals
explicitly, and handle guard results before reasoning about pool capacity.
The same room argument applies at both reservation sites. The two
planners produced identical source and pin files.

The [plan](retry-plan.json) rehashes all 6,345 sources and reparses
16 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.
