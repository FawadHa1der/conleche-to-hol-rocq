# Joint source selection for worker list and reader return proofs

The [comparison](compare.py) checks the complete union from four
input plans, retaining each target in its original order.

| Plan | Additional modules | Status |
| --- | ---: | --- |
| [Worker and call audit](../agua-worker-call-audit-v1/README.md) | 7,186 | Recursive kernel review |
| [Worker entry and string interner](../agua-worker-nstr-entry-v5/README.md) | 40 | Compiler and origin checks |
| [Return to the traversal](../x64-rom-eq-return-v3/README.md) | 7 | Compiler and origin checks |
| [Handoff and typed observation](../agua-worker-list-handoff-v1/README.md) | 2 | Source selection only |

The [two planners](comparison.json) reproduced byte-identical plans
and source pins for 117 targets, 7,235 modules and 99,232 direct
imports. The full parse took 8.2826 seconds. Rehashing all source
files and parsing the 49 additional modules took 0.7126 seconds.
This timing compares source planning only.

Run `python3 -B verification/cloud/evidence/agua-worker-eq-selection-v1/compare.py`
from the checkout root with the generated source trees in place.
The [delta](delta.json) is provisional. Verify the worker selection
and regenerate the union after any source changes. Before a kernel
launch, pin the full dependency closure, recheck all successful
compiler origins and retain both dependency reports and all inputs.

No new kernel credit. `recursive_kernel_checked=false`,
`proof_acceptance=false`, `full_port_complete=false`.
