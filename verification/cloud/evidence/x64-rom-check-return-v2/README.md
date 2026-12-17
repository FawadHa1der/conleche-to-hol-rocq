# Disambiguate natural transition counts and introduce the layout before splitting inputs

Use explicit natural literals in the eight local predicates over ticks.
In both presize derivations introduce the layout before destructing the
reader conjunction so its local definition survives. This covers the
same patterns in the blocked dependents of the [first run](../x64-rom-check-return-v1/README.md).
The statements and the executable stay unchanged.

The [plan](retry-plan.json) rehashes all 1,787 sources and reparses
6 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,730 verified reuses, 33 new successes,
5 direct failures and 19 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,891 files and the [origin check](check-origins.log) verified
1,763 successful compiles across 23,694 files.

The trigger in the two previous failures is gone. Two dependencies
were missing from the imports, the reader preservation proof failed
to infer its bound and a prefix binder shadowed Cap. The install
source timed out at 300.16 seconds during conversion. The
[focused proof](../x64-rom-check-argument-focus-v1/README.md) completed in 3.32 seconds
and awaits compilation in the full selection.

No new kernel credit is claimed. `full_port_complete=false`.
