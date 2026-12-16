# Linux compilation of the prepared sequential return

All nine [targets](diagnostics.json) compiled with 2,060 modules
and 25,031 imports. The [origin check](check-origins.log) verified
25,014 files for all 2,060 compiles. The [previous run](../agua-elf-main-return-v4/diagnostics.json)
compiled seven new modules and stopped at an integer comparison
parsed in the natural-number scope, blocking five more modules.
Opening Z_scope after the final imports let this build reuse
2,054 successful compiles and finish the six remaining modules.

The [compiler queries](queries.json) report closure under the global
context for two groups of 21 and four claims. The [review](check-queries.py)
checks the exact source ranges, names, logs and receipt hashes.
Repeat at the original build locations with

```sh
python3 -B check-queries.py | cmp - queries.json
python3 -B review.py /workspace/.proof-native/agua-elf-main-return-v5 | cmp - diagnostics.json
```

Both [plans](delta.json) use the [same base](../agua-elf-print-request-v1/plan.json)
as v1. Each build archive contains the plan and pins and all local
receipts. Restore original compiler objects from the producing runs.

[sequential_return](../../../../rocq/AguaLELFMainReturn.v) starts at
the job-count load on a prepared image, heap, input and stack.
For a bounded input and signed job count below two, it reaches the
checker CALL, output dispatch and main's return to its caller. It
tracks the bytes required by the service and characterizes RAX codes
0 through 3. Status zero requires both a non-exhaustion result and
CompletedPending. The theorem assumes a [service](../../../../rocq/X64OutputService.v).
The [model](../../../../rocq/X64OutputServiceModel.v) witnesses the
contract for distinct puts and printf addresses. Startup, actual
library implementation and IO, parallel execution, exit and the full
source correspondence remain open.

The recursive kernel audit is pending. `full_port_complete=false`.
