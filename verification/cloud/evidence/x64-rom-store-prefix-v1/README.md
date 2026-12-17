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
