# Combined local calls and assumption reports

Use this diagnostic in place of separate runs of the [local failure
selection](../agua-local-failure-v1/README.md) and its predecessors.
It contains all 6,794 original modules and their dependency edges, five
new worker modules and five grouped reports. The full selection contains
6,804 modules and 89,281 direct imports.

The worker drafts cover five level insertion cases in either scratch
mode and reduce the other interners to physical read preservation.
Child presence for successor and both maximum constructors, the live
pool slices, literal tags and memo misses still need proofs. These
results alone would not give local correspondence.

The [comparison](comparison.log) against commit `8d93d3d21` checks the
original source hashes, the unchanged prefix through every module end,
and the exact original ordered theorem list in each group. All 257
qualified names occur exactly once. The 69 uncompiled reports are
replaced by five commands, each its own target so a failure does not
block unrelated diagnostics. No module in either compiler origin was
edited. Recheck the source comparison with `python3 -B compare.py`
at this selection commit. The earlier [timing analysis](../agua-open-startup-all-v1/README.md)
motivates the grouping. Runtime savings have not been measured.

Expand the shared [delta](delta.json) before the diagnostic. The
[selection](selection.log) and [tests](plan-tests.log) concern plan
integrity only. No compiler or recursive result for the new work.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-local-reports-v1/inputs" "$p/agua-local-reports-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
