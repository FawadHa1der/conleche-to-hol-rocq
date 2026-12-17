# Trace the two stores in the first reader copy

Extend the [pointer setup](../x64-rom-copy-prep-v3/README.md) with
six source modules under X64DriverRomCopy. The goal is 17 more
numeric instructions through rom_name +749. After each store the
machine should still implement the new source heap. The second load
must use the memory after the first store. Prove separation from the
code and the reader stack using the existing ABI geometry.

The [mapped goal](../../../../rocq/X64DriverRomCopy.v) keeps the
original reader, placement, text and separation hypotheses.

The [plan](retry-plan.json) rehashes all 1,565 sources and reparses
6 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

The [separate source comparison](source-comparison.log) matched the
470-byte span, including the 42-byte copy, against the pinned PIE
text, instruction boundaries and transfer targets. It checks the
proposed path. Only numeric execution can establish the taken branches.

## Compiler diagnostic

The driver exited 1 with 1,559 verified reuses, 2 new successes,
2 direct failures and 2 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,198 files and the [origin check](check-origins.log) verified
1,561 successful compiles across 20,222 files.

X64RomCopyBytes and X64RomCopyStore compiled. The 45-second
diagnostic stopped twice. The branch proof was comparing the
concrete state, and the pin load was converting the store on a
different array. The two higher-level proofs remain blocked.
No new kernel credit is claimed. `full_port_complete=false`.
