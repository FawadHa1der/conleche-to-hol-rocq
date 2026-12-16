# Separate worker diagnostics

The [combined retry](../agua-ordered-workers-v2/README.md) spends
significant time closing the proof of writes to a 19-slot record.
[This selection](delta.json) uses eight targets with no dependency
on that record, the separate block lengths or the x64 malloc path.
It contains 3,530 original modules and 41,432 imports, including
99 of the original 146 modules requiring compilation.

The [read path](../x64-main-read-local-v1/README.md) contains another
28 of the 146. The selections have 416 dependencies in common, all
eligible for compiler reuse at the first forecast. The remaining
19 new modules and their joins are still required for the
[full selection](../agua-ordered-workers-v1/README.md).

Each delta uses the [same base](../agua-elf-request-rows-v1/plan.json).
This split schedules the independent work early and still requires
the complete build and recursive check. `full_port_complete=false`.
