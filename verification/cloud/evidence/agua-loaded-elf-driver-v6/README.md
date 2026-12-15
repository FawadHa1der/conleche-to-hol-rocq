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

## Complete compilation

The [driver](driver.log) finished all 1,333 modules with ten new
compiler results. This includes the original error code on a non-fuel
failure, the phase and heap observations, and all six theorems
queried in AguaLELFChecker. The final module took 220.17 seconds
with 1,977,880,576 bytes of sampled peak group RSS. All 25 assumption
queries across the ten new modules reported closed contexts.

[Receipt inspection](check-origins.log) verified 15,914 files and
all 1,333 compiles. The [build archive](build.tar.gz) excludes
compiler objects. The [second archive](new-compiler-outputs.tar.gz)
contains the ten new objects. The other 1,323 have the same digests
as in [v4](../agua-loaded-elf-driver-v4/README.md).

The statement `bytes_phase_heap` uses a single numeric execution
from prepared buffers, a fixed load bias and the checker file slices.
It has an explicit space bound on the two byte lists. A successful
return includes the final phase heap representation. The theorem
also permits a resource exit or a specific non-fuel error. It starts
at ca_start and assumes the modeled mapping and call. It leaves the
Linux loader, runtime correspondence and source semantics outside
the claim. See the [kernel plan](../agua-loaded-elf-driver-v7/README.md).

For recovery in a fresh environment use
`python3 -B verification/cloud/restore_rocq_origins.py agua --continuation`
to check a private reconstruction. Use `--restore` only when all
destination paths are absent. Run the printed receipt check under
the pinned switch after restoration. The [dry run](restore-dry.log)
checked 30,119 files and reconstructed both immediate chains of reused
objects, including the v5 timeout. All 30 [recovery tests](restore-tests.log)
passed. Recovery does not execute archived code or give kernel credit.
