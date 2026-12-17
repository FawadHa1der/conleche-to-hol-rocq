# Avoid evaluating the concrete pin loop during conversion

The [previous attempt](../x64-rom-check-return-v2/README.md) stopped at
300.16 seconds while checking `intern_argument`. This
[proof](AguaLInstallSource.v) uses the unchanged induction on an
arbitrary list. It first proves the fact about local zero across both
writes to local two, with the data, memory and starting state abstract.
Only then does it supply the original ROM bytes and presized heap.
The conclusion and all definitions are unchanged.

The [verification](verified.log) checked the 1,763 compiler objects,
dependency and compiler receipts and process status. Compilation
finished in 3.32 seconds. No object from the [trial](build.tar.zst)
is eligible for reuse. The full driver must compile the proof and the
integrated audit must still check it.

`proof_acceptance=false`, `full_port_complete=false`.
