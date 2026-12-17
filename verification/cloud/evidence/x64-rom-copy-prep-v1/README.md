# Reader copy preparation in the mapped text

The worker passed the [combined compiler diagnostic](../agua-worker-copy-prep-v3/README.md)
for its own target. This reader retry uses the fully qualified frame
lemma from AguaLArenaWriteRecord. It selects the 1,559-module closure
of X64RomMappedPrep, with 22,764 imports. Of the preceding 3,994 modules,
2,435 lie outside this closure. Only X64RomArenaSource changed.

Expand [the delta](delta.json) as in [the original diagnostic](../agua-ordered-effects-v1/README.md).
The compiler still checks both dependency reports and all compiler
origins. The worker and reader need a combined recursive check.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,551 verified reuses, 0 new successes,
1 direct failures and 7 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,158 files and the [origin check](check-origins.log) verified
1,551 successful compiles across 19,995 files.

The cursor read itself passed. The 45-second limit was reached
while converting the subsequent three local writes as part of a
single statement that also contains both bounds checks.
No new kernel credit is claimed. `full_port_complete=false`.
