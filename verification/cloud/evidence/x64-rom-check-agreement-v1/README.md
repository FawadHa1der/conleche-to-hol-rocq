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

## Compiler diagnostic

The driver exited 1 with 1,792 verified reuses, 5 new successes,
1 direct failures and 3 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,686 files and the [origin check](check-origins.log) verified
1,797 successful compiles across 24,705 files.

The X64CheckAFuel timeout left two comparison modules and the combined
assumptions report blocked. The last completed tactic selected the
second case of source_exhausted. A [focused diagnostic](../x64-rom-check-fuel-focus-v1/README.md)
checks the contradiction in Run explicitly.

No new kernel credit is claimed. `full_port_complete=false`.
