# Worker entry and the block workspace

The [four-target selection](delta.json) uses the [request plan](../agua-elf-request-rows-v1/plan.json)
as a base. It covers 3,278 modules and 38,115 imports. The
[receipt forecast](forecast.json) found 3,253 matching compiles
and 25 fresh dependencies including 23 new files. This is a draft
selection. Compilation and recursive checking remain pending.

## Scratch storage

The existing `constructed_level_scratch_closed` proves that the history
in `NameLevelState` never opens scratch. The worker runs after
`scratch_enter`. The [diagnostic theorem](../../../../rocq/AguaLPendingGraphConflict.v)
uses the control word in the worker heap to show the incompatibility.
Consequently the older conditional worker results cannot by themselves
justify the graph extension at any actual visit.

The [graph transfer](../../../../rocq/AguaLPendingGraphVisit.v) uses
`NameLevelInvariant`, preserving both physical stores and graph
equations across scratch reset. It tracks name, level, universe list and
expression views. At the first visit there is no earlier body premise.
For later visits the proof still requires the earlier calls to
`check_value_group` to preserve old persistent views, the observations
and the lifetime of persistent level children. The installation
transition and migration of the comparison and cache proofs are separate.

## Array 200

[The major agreement](../../../../rocq/AguaLPendingBlockAgreement.v)
tracks allocation, the saved cursor, record writes and class reads.
The target is `majorR = majorT` directly from `Sites`. The proposed
layout reduction still requires `forms = nf`, `ctors = U nc` and
`nrT = nr`. `full_port_complete=false`.
