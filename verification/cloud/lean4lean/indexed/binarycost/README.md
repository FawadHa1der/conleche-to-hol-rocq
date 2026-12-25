# Width two costs five more references

For the four singleton forwarding counts 99,999, 100,000, 999,999
and 1,000,000, a width-two table needs **at least 45 body references
and 26 rows**. One table attains both minima. Thus the prior lower
bound of 41 is strict. [Price.joint](Price.v) gives the entire region
of feasible budgets at this width. Its row parameter n allows n+1 rows.

[Price.frontier](Price.v) transfers the region to publicly admitted
tables at any fixed head-let analysis depth, counting recognized
references after sweeping and stripping. Nonempty final residuals
are allowed. It also transfers to the typed let family with identity
probes over arbitrary arrow trees. As in [Trade](../zeta/Trade.v),
expansion lengths include paths that would exhaust a round limit.

## Why the first boundary costs 35

Shift each score x to x+1. An empty word gives 2, a unary word
increments a price, and a binary word adds its two input prices.
Charge the two inputs separately even when they coincide. For c
references the maximum shifted price is bounded by

    (2 + c mod 2) × 2^(floor(c/2)).

[Ceiling](Ceiling.v) proves the upper bound with the equivalent
unshifted recurrence starting at 1 and 2, then doubling the entry
two places back and adding one. The ceiling alone allows a shifted
price of 100,000 on 32 references.

[Probe](Probe.v) rules out even 34. Work backwards in unshifted
scores using [Demand.peel](../zeta/Demand.v). Select a subset of
outstanding references supplied by the last row and let t be the
sum of their multiplicities. If t is positive, subtract t from the
outstanding score, charge the row length, and pass t to each input.
If t is zero, positivity implies the entire outstanding list survived.
Skip that row without decreasing the search depth. This matters
because the lower bound permits arbitrarily many unused and empty
rows. The test checks the weighted ceiling and divisibility for
uniform weights. Search exhaustion returns true, so only rejection
proves impossibility. A depth of 35 yields a checked rejection.

## Combining the boundaries

[FourRows.project](../zeta/FourRows.v) retains scores through
99,999 while preserving width and charging only rows in that range.
It follows that those rows alone cost at least 35. Going to the
next score costs at least one more. [Ternary.gap](../zeta/Ternary.v)
requires eight further references between 100,000 and 999,999.
The final neighbor costs at least one. The independent row bound
comes from [Family.binary](../peel/Family.v).

The witness starts with twenty rows reaching shifted price 100,000
in 35 references. Increment it once for the adjacent target. Reuse
100,000 to form 2, 4, 8 and 10 times its value, then increment the
last result. The entire table has 26 rows and 45 references.

## Independent experiment

From indexed, run `node binarycost/search.mjs`. The forward search
on increasing shifted prices visited 445,636 recursive calls at
budget 34 without a witness. At 35 it found the prefix after 371,794
calls. The script reconstructs all unshifted scores and checks the
final graph. Neither visit count is a proof assumption. The Rocq
lower bound uses the separate backwards test.

## Every width and every body-dependent rewrite budget

[Transfer.public](Transfer.v) lifts the finite decision procedure to
the guarded beta and let transformation at any function from bodies
to budgets. All positive targets are allowed. The lower bound uses
chronology of translated declarations. For the converse the original
tagged graph stays unchanged at every budget. These are feasibility
results over all tables. Individual tables can expose additional
forwarding rows after rewriting.

For the four targets and unrestricted row count,
[Transfer.spectrum](Transfer.v) gives the same minimum on these
public sources and on the typed let family. With the listed row
budget each minimum is attainable. At any smaller row budget the
same minimum is impossible.

| Maximum width | Minimum references | Minimum rows at that expense |
|---|---:|---:|
| 0 | Impossible | — |
| 1 | 999,999 | 1,000,000 |
| 2 | 45 | 26 |
| 3 | 40 | 20 |
| 4 | 40 | 18 |
| At least 5 | 40 | 16 |

The unary proof works for any finite target list. An increasing chain
of identities and unary calls through score d needs exactly d rows
and d−1 references, and provides every smaller positive score too.
