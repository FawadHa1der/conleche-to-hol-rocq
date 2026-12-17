# Follow descriptor initialization to ca_enter

The [source comparison](comparison.json) preserves all 1,809 modules
of the [numeric guard](../x64-rom-guard-prefix-v1/README.md) and adds
seven proof modules and [39 queries](queries.json). Both planners agree
on 1,817 modules, 27,529 imports and 25 targets.

The new proofs compare entire X64 effects in a sequence of descriptor
groups. Each group uses the memory produced by the previous group.
The target mapped_enter includes the same numeric ABI run, a 24-step
guard, 10,901 descriptor instructions and a three-instruction tail.
The proof must preserve the stream including shorter executions and
account for the possibility of early return. Execution from ca_enter
to the anonymous miss still needs alignment.

This is a source plan. `proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,809 verified reuses, 0 new successes,
1 direct failures and 7 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,675 files and the [origin check](check-origins.log) verified
1,809 successful compiles across 25,006 files.

The sole new compiler command reached the wall limit in
X64StoreNumericBytes.numeric_load. The timing trace ends immediately
after Proof. The next tactic destructs the literal then attempts
reflexivity on the full symbolic payload. The seven dependent modules
did not compile in this attempt. Preserve the exact decoder and all
public proof statements when factoring the payload calculation.

No new kernel credit is claimed. `full_port_complete=false`.
