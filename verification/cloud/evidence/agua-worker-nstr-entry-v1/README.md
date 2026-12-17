# First physical stack reservation and worker list inputs

The [selected plan](comparison.json) includes all 23 drafts from the
[first result selection](../agua-worker-nstr-return-v1/README.md),
eleven worker modules and six x64 modules. All 4,025 shared entries
match the [112-target request](../agua-worker-call-audit-v1/README.md).
It defers the [handoff and typed observation](../agua-worker-nstr-guard-v1/README.md)
until their immediate prerequisites compile. This avoids restaging
2,166 extra dependencies on early retries. The [two planners](compare.py)
matched on 4,065 source pins and 53,464 imports in 0.4554 and 6.8336
seconds respectively. Both coqdep checks are still required.

The [worker draft](../../../../rocq/AguaLPendingTempListEntry.v) follows
the stores through intern_ls, the three level walkers, array 144 and
the two string paths. It requires initial list widths and pin 53
along with the other table and worker premises.

The [byte comparison](guard.py) reproduced the [five instructions](guard.json)
from the archived ELF. The [numeric prefix](../../../../rocq/X64NumericPrefix.v)
requires each input state to precede every allowed stopping point.
The [driver draft](../../../../rocq/X64NstrGuardResult.v) combines the
first 240 steps with the 408-byte test and the 128-byte allocation.
The remaining execution uses the same unused choices. Fuel and stack
exhaustion later in the call are open. The byte check alone gives
no machine execution result.

Reconstruct the compiler inputs once in a fresh directory.

```sh
e=verification/cloud/evidence
d="$e/agua-worker-nstr-entry-v1"
python3 -B "$d/guard.py" | cmp - "$d/guard.json"
python3 -B "$d/compare.py"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
```

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
