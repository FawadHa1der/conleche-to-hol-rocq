# When a second universe changes everything

Keep the [two-constructor indexed proposition](LIMIT.md). Its family
and both constructors still have one level parameter u. Each named
dependent recursor now has its own finite list of extra level
parameters. They are instantiated independently at each use.
The motive level v can use u and any of these extra parameters.

**Total collapse occurs exactly when both conditions hold.**

1. Some recursor can produce a positive level at index level zero.
2. Some recursor's motive level genuinely depends on an extra
   parameter.

These can be different recursors. With just the shared parameter
the second condition is impossible. This explains the earlier
[negative result](COMPOSITION.md) and where it stops applying.
The statement concerns LeanPort's **declarative** histories.
The executable admission obstruction below applies to this same
family and both fixed constructors.

## Three indistinguishable starting points

Write S(j) for equality of the two Church selectors at level j.
Run each row alone, then adjoin the same recursor with constant
motive level 1 inside the declaration. The second parameter w is
available in every row, even where unused.

| Motive level | Alone | With 1 | S(fresh parameter) with 1 |
|---|---|---|---|
| imax 4 u | rank 0 only | ranks 0 through 4 | fails |
| imax (u+1) u | rank 0 only | every numerical rank | fails |
| imax w u | rank 0 only | total collapse | holds |

[FlexExample.dormant](FlexExample.v) proves the same answer for
**every** well-scoped query in isolation. Exactly the levels
equivalent to zero pass. In the third row, the new rule supplies S(1).
Specialize u to 1 and w to a free level. The original recursor now
produces S(max(w,1)). This is unbounded, so the
[general selector theorem](../dependent/spectrum/README.md) gives
total collapse. Neither original member of that pair suffices alone.

In this work, numerical collapse covers all legal judgments with
zero universe parameters, including open term contexts. Total
collapse covers every universe-parameter count. Both are statements
about definitional equality in valid contexts. The terms being
compared and their type must be legal for the environment.

## The two tests

[FlexDecl](FlexDecl.v) gives a finite list of distinct recursor
names, fresh for B, L and R. K(n) gives the number of extra parameters
for name n. Its level expression has scope 1 + K(n). Each recursor
has the dependent telescope and both closed computation rules, at
its own arity. The proofs establish `VInductDeclWF` and
`VEnvDeclsWF` for this concrete family over the empty environment.

For each motive evaluate two substitutions.

* **Sample** at v(u,1,…,1). Take F(u) to be the maximum of the
  samples, or zero for an empty list. The start test is F(0) > 0.
* **Probe** at v(1,t,…,t), using the same fresh variable t in
  every extra position. Check whether any probe has no finite
  ceiling. This is a syntactic decision using `Spectrum.ceiling`.

[FlexLevel.free_iff](FlexLevel.v) proves that unboundedness of the
probe is equivalent to failure of independence from the extra
parameters. The quantifiers on independence range over all index
values and all extra valuations. The probe never needs different
variables in different positions. The central step in `freeze`
handles imax. A guard vanishing when every parameter is one is
identically zero, so its left subtree can be ignored globally.

[FlexTransfer](FlexTransfer.v) proves S(u) implies S(v(u,…)) for
arbitrary well-scoped instances in any well-formed host carrying
the required signatures and equations. Some installed recursor
attains the sampled maximum at each step of the numerical orbit.
A positive start gives S(1) by downward closure, so a single
unbounded probe then suffices, as in the third row.

## Proving that the tests miss nothing

[FlexGraph](FlexGraph.v) interprets a recursor at its whole list
of levels and both constructors at the first level only.
[FlexBounds](FlexBounds.v) uses that common interpretation in
two ways.

* When F(0) is zero, no extra valuation can activate a motive at
  zero. The cut at zero validates every equation and separates all
  positive ranks. This case includes a dormant unbounded probe.
* When every probe is bounded, each motive agrees identically
  with its sample. Any numerical barrier b with F(b) ≤ b validates
  the whole list. The eventual model also validates it and separates
  a free parameter, even with no finite barrier.

[FlexSpectrum.exact_test](FlexSpectrum.v) gives a decision for
every well-scoped selector judgment. After ruling out total collapse,
an unbounded query always fails. For a query equivalent to a numeral
j, apply the earlier unary test to F. If F starts positive and has
positive eventual offset, all numerical ranks pass. Otherwise j
passes precisely when j ≤ F(F(0)). Thus testing only the samples
can mistake total collapse for a finite cutoff. In the third row
above, substituting 1 for w gives a cutoff of just 1.

[FlexProgram](FlexProgram.v) also characterizes universal typing
of open programs with arbitrary binder and output arrow trees.
It is equivalent to the start test. Once that test passes,
`DefEqInjectivity` fails. In this region, weak-head preservation
for empty patterns, parallel soundness and sorted product cancellation
each hold exactly when an extra parameter can influence a motive.
Their recovery here is a consequence of total collapse. It provides
no assurance of a safe type theory.

## Common extensions and the sharp bound of two

Fix the arity assignment K for all names. An extension prepends a
common recursor list inside the block and must be valid on both
sides. [FlexContext.contextual_exact](FlexContext.v) gives a
decidable complete invariant for agreement on selector tests under
every such extension.

* Remember whether the block starts positive.
* If any probe is unbounded, record that fact. No numerical
  barrier above zero matters once a positive start is available.
* Otherwise retain the previous [unary profile](PairInvariant.v)
  for the list of samples.

Necessity uses the original S(1) test and a fresh constant-one
recursor. With this seed a symbolic query detects precisely the
unbounded-probe bit. When it fails, numerical queries recover the
unary barriers. Sufficiency follows by taking the union of the two
lists' start and probe witnesses with those in the common extension.

[FlexPair.two_suffice](FlexPair.v) proves that at most two original
entries with their original arities preserve this invariant. With
an unbounded probe, retain a witness for it and one for the start
if needed. Otherwise lift the previous pair selection through the
sampling map. The third row proves sharpness. This preserves
selector judgments under the specified additions. General theory
equivalence and arbitrary later declarations are outside the theorem.

## Admission and experiments

[FlexGate](FlexGate.v) projects a proposed list by reading the first
level for the family and all levels for each recursor. The three
example pairs project to the indicated histories. Each proposed pair
declines below fuel 2 and is rejected as malformed from 2 on. Even a
single recursor with the extra parameter and the canonical name
fails. More generally, any accepted proposal list for these fixed
headers that projects via this reader to a valid block in our class
cannot yield total collapse in that block over the empty environment.
Admission forces a single recursor with no extra parameters. This
does not classify arbitrary prior environments.

[independent.mjs](independent.mjs) checks ordered expressions through
seven nodes with two extra parameters. It enumerates distinct
evaluation tables using ranks 0 through 12 and extra values
0, 1, 2, 4, 12, 24 and 25. It compares sampled dependence with the
difference between the last two diagonal values at index 1. Direct
closure of each list records ranks through 12 and whether that
difference is visible at any reached input.

There were 757 tables, including 717 showing dependence and 61 of
those dormant at zero. Of 286,903 unordered pairs including repeats,
578 agreed alone and differed after adding 1. In 1,891 pairs the
difference on the large diagonal became reachable only together.
Among 364 triples of distinct profile representatives, 113 needed
two members for the tested observations. The counts describe finite
samples. The unbounded conclusions come from the proofs above.

See [the machine results](EXECUTION.md), [replay guide](REPLAY.md)
and [remaining issues](RESEARCH.md).
