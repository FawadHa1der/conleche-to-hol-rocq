# Observing a reply before specializing the checker

Both [direct proofs](../agua-loaded-elf-driver-v5/README.md)
exhausted the five-minute compiler limit on the verdict module.
The [new proof](../../../../rocq/AguaLDriverObservation.v) first
relates RDX and RAX to a general staged reply. A second lemma moves
a propositional equivalence through the active-status test. The
specialization uses the original checker result and acceptance
equivalence. The checker, source verdict, driver theorem statement
and two assumption queries are unchanged.

The [timed test](../agua-loaded-elf-driver-v4/generic-trial.tar.gz)
compiled this source in 2.46 seconds against the 1,323 earlier
objects. Its two assumption queries reported closed contexts.
The [launch](../agua-loaded-elf-driver-v4/elf-observation-time-v3.launch.json)
and [return](../agua-loaded-elf-driver-v4/elf-observation-time-v3.terminal.json)
cover the focused trial only.

The [integrated plan](plan.json) changes one source digest from v5.
All 1,333 modules and 18,311 imports remain in place. The incremental
compiler reused 1,323 results, compiled AguaLDriverObservation in
3.16 seconds and compiled AguaLNumericChecker in 74.52 seconds.
The numerical execution theorem still permits resource decline.
The recursive audit and higher-level interpretation of the staged
checker are open. `full_port_complete=false`.
