# Isolated HOL proof diagnostic for row 568

Check the exact five propositions, rules, witness registrations
and constants in the [candidate](../hol-rows-568-715-v2/README.md)
using the pinned Linux HOL core. The [selection](ranges.json)
contains 848 original declarations. The original SOURCE_BIND_SUCCESS
proof is replayed. The diagnostic traces 21 tactic sites, verifies
completed proofs against their conclusions and requires a closed
context. No diagnostic object enters a full replay. This test
has zero registry or port credit.

The [five tests](monitor-tests.log) and [source preview](preview.json)
passed. The monitor uses the standard Linux driver waitpid recorder.
Each command uses the existing locked arithmetic diagnostic runner
with the 120 second, 1 GiB RSS and 7 GiB reserve limits. No prior
project object is imported. From repository root use the recorded
Python interpreter with -B -u and the exact monitor, driver and
build paths for a fresh run.

`proof_acceptance=false`, `registry_credit=0`, `full_port_complete=false`.
