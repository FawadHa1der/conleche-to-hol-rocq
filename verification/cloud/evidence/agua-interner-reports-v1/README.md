# Worker record insertion on both tiers

This extends the [grouped selection](../agua-local-reports-v1/README.md)
to 6,811 modules and 89,414 direct imports. It retains all prior edges
and adds six proofs and their assumption report. Two prior drafts now
require preservation of valid literal tags. They obtain the initial
validity from the expression graph. This is a proof change after the
source comparison in `bbaa069f8`.

For a successful reached interner, the draft uses the old row reads
and new row contents of its actual push, on either tier. The residual
`Children` concerns the physical arguments of successor, maximum and
conditional maximum at the call. Pool effects and level memo misses
still appear in the reduction, along with the separate obligations
of the local simulation.

Expand the shared [delta](delta.json) before the diagnostic. The
[selection](selection.log) and [tests](plan-tests.log) concern plan
integrity only. No compiler or recursive result for the new work.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-interner-reports-v1/inputs" "$p/agua-interner-reports-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
