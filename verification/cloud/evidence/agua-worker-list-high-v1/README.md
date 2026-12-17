# Loaded scratch and ROM stack cases

The proposed extension of [list stores v2](../agua-worker-list-stores-v2/README.md)
uses the scratch flag to rule out tier-zero insertions by str_ls1 and
intern_ls_iw. The tier proof covers writes by str_ls1 and nine
binary writers. The ROM stack proof follows the five level guards,
the writer of array 138 and the copy loop. It removes rom_levels
from the insertion cases and stk_pool from the write cases.

The conditional endpoint `AguaLPendingTempListAfterRom.both` still
requires nonempty surviving payloads for node_const, pi_ls and
pre_node_const, and the 14 owners listed by `rest`. It retains
the worker handoff, table, control and call hypotheses.

The [two source planners](compare.py) agreed on [6,074 modules](comparison.json)
with 80,350 imports and five targets. The previous four targets
remain first. The ten new modules await compiler and kernel checks.
To repeat the comparison run

```sh
python3 -B verification/cloud/evidence/agua-worker-list-high-v1/compare.py
```

`proof_acceptance=false`, `full_port_complete=false`.
