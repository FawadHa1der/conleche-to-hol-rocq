# Combined compiler selection

Use [this delta](delta.json) against the [request base](../agua-elf-request-rows-v1/plan.json)
for the first diagnostic. It includes the previous
[workspace](../agua-workspace-calls-v1/README.md) and
[buffered x64](../x64-buffered-entry-v1/README.md) selections.
They overlap by 1,582 modules. The [forecast](forecast.json) selected
3,384 known compiles from four origins. It leaves 83 compiles in the
3,467-module selection with 41,537 imports.

The [comparison](comparison.log) retains all 226 qualified names and
unchanged proof bodies across 78 uncompiled modules. It replaces their
78 trailing reports with three queries. They are independent targets so a
source error in one group still allows checking unrelated queries.
Run `python3 -B compare.py` in this directory at the selection commit.
When checking a later fix use a fresh plan and pins. All
[85 static tests](tests.log) passed with the grouped sources.

* The [workspace](../../../../rocq/AguaLPendingIwLayout.v) uses
  `Reached` with `Sites` for the former, constructor and recursor
  counts. The saved major count follows from `Sites`. The four
  equalities yield the existing `Workspace` specification without
  an extra array length hypothesis.
* The graph target checks the incompatibility of a closed history
  with an open worker and develops the replacement. This selection
  precedes the [worker migration](../agua-open-workers-draft-v1/README.md).
* The buffered target carries the same machine and remaining choices
  from the serial CALL through the checker return. The service model
  and preallocated caller and region memory still apply.

Compilation and recursive checking remain pending.
`full_port_complete=false`.
