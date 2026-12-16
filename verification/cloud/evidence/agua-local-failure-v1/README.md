# Local failure at an open worker entry

This selection extends the [CLI cases](../agua-cli-cases-v1/README.md)
by nineteen source modules for a single diagnostic on 6,794 modules
and 89,079 direct imports. The two planned origins supply 6,482 matching
modules. The 312 others include existing source dependencies.

* The named ROM path is reduced to pool resources for later named guards.
  Initial resources come from the actual pin call. The immediate and
  promotion arms of the installation fold still need their effects.
* For inference and normalization the worker proof requires local graph
  and memo facts on the reached calls. It retains the source equations,
  physical reads, theorem traversals, comparison and state obligations.
* Given the remaining installation premises, the proposed failure lemma
  finds an actual open scratch graph at the first failed source worker.
  It identifies a violation of the local call obligations at that row.

These are conditional reductions. They do not prove agreement of source
and machine or establish that the reserved names match.

Expand the shared [delta](delta.json) before the diagnostic. The
[selection](selection.log) and [tests](plan-tests.log) concern plan
integrity only. No compiler or recursive result for the new work.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-local-failure-v1/inputs" "$p/agua-local-failure-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
