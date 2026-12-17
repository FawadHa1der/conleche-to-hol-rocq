# Align the prologue, dispatch and mode selection

The [complete and incremental plans](comparison.json) agree on 1,822
modules, 27,658 imports and 27 roots. Reuse verified compiler results
from [the mapped store run](../x64-rom-store-prefix-v4/README.md).
The four proof files have [41 public queries](queries.json).

The proposed mapped_check_a extends the same ABI run by 12 instructions
at ca_enter, three for dispatch and 14 for mode selection. Keep the
early return case and justify the successful fuel branch from the
existing state. Capacity checks, pin validation, presizing and the
reader path still need alignment.

No compiler or kernel credit follows from this source comparison.
`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,817 verified reuses, 1 new successes,
2 direct failures and 2 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,703 files and the [origin check](check-origins.log) verified
1,818 successful compiles across 25,193 files.

The shared segment proof compiled. The push continuation updates
RSP and differs from an ordinary store. The local branch address
uses Z.of_nat of the encoded width. The final proof and its report
remain blocked.

No new kernel credit is claimed. `full_port_complete=false`.
