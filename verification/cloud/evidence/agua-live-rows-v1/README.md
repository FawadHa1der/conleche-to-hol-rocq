# Live scratch rows before worker pool calls

This extends the [pool selection](../agua-worker-pool-v1/README.md)
with two modules and retains the same twelve targets. The worker
simulation and combined report use the new payload result.

On reached successful calls to `rom_lit`, `str_ls1` or `spn_ls`, the
proof uses the old pool cursor to delimit the prefix. For each nonempty
live high-tier literal or universe list, its offset plus length must
fit below or at this cursor. Empty rows need no such bound.

The twelve arithmetic primitives retain the payload agreement
obligation. The level children and memo miss reads remain separate
premises, as do the actual source computations. This diagnostic shares
all existing work on installation, parsing, output and mapped x64
execution.

Expand the shared [delta](delta.json) before the diagnostic. The
[selection](selection.log) and [tests](plan-tests.log) concern plan
integrity only. No compiler or recursive result for the new work.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-live-rows-v1/inputs" "$p/agua-live-rows-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
