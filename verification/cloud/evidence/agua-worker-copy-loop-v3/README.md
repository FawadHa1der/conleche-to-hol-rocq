# Bound constructor results on the path to intern_sort

Extend the [six-caller proof](../agua-worker-copy-loop-v2/README.md)
with physical successor and imax store invariants. Apply the two
saved continuation equalities in order on the memo miss path.
The joint endpoint retains explicit conditions on memo slots and
the earlier list and substitution read sites.

The [plan](retry-plan.json) rehashes all 3,853 sources and reparses
5 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 3,853 compiler results across
48,913 files. There were 3,847 matching reuses and 6 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 7,795 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [joint constructor proof](../../../../rocq/AguaLPendingTempConstructorOrdered.v)
supplies the successor and imax handle bounds directly. It uses
the actual probe index on a hit or the push count on a miss.
The fresh sort-row path retains a condition on matching memo slots.
Substitution reads, list rows, initial physical invariants and the
other worker premises are still required.

These additions await recursive kernel checking. `full_port_complete=false`.
