# Preserve reader slots across register changes

Derive the saved handle and unchanged slots from the individual
register updates. Supply the exact argument vector and fuel when
composing parameter sources. Keep all 21 targets unchanged.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,996 verified reuses, 1 new successes,
1 direct failures and 14 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,065 files and the [origin check](check-origins.log) verified
3,997 successful compiles across 51,508 files.

The parameter joint proof compiled and printed a closed assumption
report. The reader now checks preservation of the saved handle.
The single remaining direct failure is a timeout when applying
the twelve-step lemma to the child return and frame projections.
No new kernel credit is claimed. `full_port_complete=false`.
