# Check the mapped and fuel comparison together

The [matched plans](comparison.json) preserve all 1,787 source rows
from [return v6](../x64-rom-check-return-v6/README.md) and add the five
ABI dependencies, eight proof files and one group of assumption checks.
The result has 1,801 modules, 27,245 imports and 21 targets.

The [independent review](check_merge.py) reconstructs the full selection
from the two previous query manifests and the saved dependency rows.
It checks all 32 names in their original order, the proof roots, the
full query command and the union of both dependency closures. The
[mutation tests](tests.log) use simulated log lines. No compiler or
kernel credit is claimed by this comparison.

The [mapped result](../x64-rom-check-mapped-v1/README.md) and
[comparison](../x64-rom-check-fuel-v1/README.md) retain the load and
reader hypotheses. Relating the two execution traces remains open.

`proof_acceptance=false` and `full_port_complete=false`.
