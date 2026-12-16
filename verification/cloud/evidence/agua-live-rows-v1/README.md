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
integrity only. The [first diagnostic](driver.log) compiled 299 new
modules and reused 6,492 successes. This includes the boot and bounded
output proofs, cursor capacity, parsed free-variable checks, ROM fold,
pin children and source installation failures. The [archive verification](verify.json)
compared all 16,130 retained files against the build. The separate
[origin check](check-origins.log) verified 6,791 successes.

Eight source errors and a timeout in FailedVisit blocked 41 modules.
The final tactic of the locate proof finished, then the compiler reached
its 300-second limit before printing the closing command. The [retry](../agua-live-rows-v2/README.md)
splits this proof. This failed run grants no recursive audit credit.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-live-rows-v1/inputs" "$p/agua-live-rows-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
