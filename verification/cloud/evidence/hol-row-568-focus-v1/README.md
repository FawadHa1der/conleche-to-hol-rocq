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

## Linux result

Both [command receipts](inspect.log) and the [driver exit](verify-driver.log)
passed. Compilation took 1.353 seconds and the isolated run took
55.661 seconds. The [trace](verify-trace.log) contains the exact five
OK markers and 22 balanced calls. The initial optional count check
expected all 21 tactic sites to run and left check-trace.log empty.
The NIL rewrite closed its goal, so the final NIL MESON_TAC had no
goal. The corrected check requires exactly that one unused site,
the preceding zero-goal result and the full theorem sequence.

The [archive](build.tar.zst.sha256) matched the live build. No new
HOL catalogue sources are accepted by this diagnostic.
