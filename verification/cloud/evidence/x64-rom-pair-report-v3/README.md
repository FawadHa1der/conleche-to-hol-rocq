# Transport written memory and the CALL return under symbolic states

Separate the vector word equality from the instruction state using
the write's input memory. Build the new call entry under a symbolic
state, with a separate equality for the actual return word.
Keep every public conclusion, all 55 report names, and both the
success and exhaustion cases.

Use the existing short diagnostic option for new modules. The two
previous conversion stalls lasted 300 seconds each. Successful new
modules up to here took at most four seconds each when rounded to
the nearest second. This attempt retains the same memory policy
and caps each new compile at 45 seconds. A timeout is a failure.
There is no change to the recursive kernel checker.


The [plan](retry-plan.json) rehashes all 1,695 sources and reparses
2 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,684 verified reuses, 2 new successes,
1 direct failures and 8 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,446 files and the [origin check](check-origins.log) verified
1,686 successful compiles across 22,579 files.

The second frame and the six or seven actual transfer instructions
compiled. The conversion under the vector store stalled while
identifying the memory of the register-only update on the saved
frame. The short limit stopped that one compile. Its dependants,
including the report, did not run.

No new kernel credit is claimed. `full_port_complete=false`.
