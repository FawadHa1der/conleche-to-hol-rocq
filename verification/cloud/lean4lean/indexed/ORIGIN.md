# When rank one forces total collapse

Consider any valid finite [shared block](SHARED.md), with a selector
level u and motive level v on each row. Both expressions may have
arbitrary successor depth and may share every parameter. Call the
valuation with all parameters zero the origin. The key condition is

> On every row, u(0) = 0 implies v(0) = 0.

This permits positive constant outputs on rows with positive input
at the origin. It also permits successors inside imax. For example,
the level imax(17,x) has successor depth seventeen but vanishes at
the origin.

**Under this condition there are only two selector spectra.**
Either the two selectors agree just at levels equivalent to zero,
or the theory is totally collapsed. In the second case some **single
original recursor** already suffices. Its row can be retained with
the same parameters and levels. This concerns valid declarative
blocks. No collapsing declaration has been admitted by the executable.

## One origin and one test per parameter

On a row of arity U test the origin and each of the U points having
one coordinate equal to one and all others zero. A hit means that
u evaluates to zero and v is positive. The executable definition
[OriginAxis.fires](OriginAxis.v) uses the default-zero convention for
trailing coordinates. `decides` proves that this list detects every
possible crossing of cut zero. It needs only the scope of v. The
linear bound counts valuations, including the origin, without making
a claim about evaluation time.

[OriginCollapse.one](OriginCollapse.v) proves that for **every** valid
block, the selectors agree at numerical rank one iff some row hits.
With the displayed condition, `binary` identifies that answer with
total collapse and `spectrum` gives the test at every scoped level,
including open levels. Given a level w, equality holds iff its ceiling
is zero or the block has a hit.

## Why the same coordinate crosses all cuts

Suppose u(xs) = 0 < v(xs) for some valuation xs.

1. An expression evaluating to zero stays zero when the set of
   positive coordinates shrinks. Their magnitudes may change freely.
   In particular u vanishes at the origin.
2. If v is already positive at the origin, there is an origin hit.
   Otherwise a structural induction finds a coordinate i positive
   in xs such that v(ys) ≥ ys[i] for **every** valuation ys.
   At max, follow a positive argument. At imax, follow its second
   argument, which is positive exactly when the result is positive.
   A successor cannot vanish at the origin.
3. At any height h on axis i we now have u = 0 and v ≥ h. Taking
   h = b+1 crosses any numerical cut b. Taking h = depth(v)+1 also
   gives the strict gap needed for escape to a free universe variable.
   The [existing activation theorem](SharedSpectrum.v) then gives
   total collapse, including the open judgments.

Under the condition the second step cannot end at an origin hit.
[OriginCollapse.single](OriginCollapse.v) proves the one-row
subblock is valid and applies the same argument inside its own world.

## Boundary and experiment

[OriginCollapse.counterexample](OriginCollapse.v) checks a concrete
one-row world with u = 0 and v = 1. It reaches rank one, fails at
rank two and does not collapse. Such rows are why the general
[cut and escape table](RAYS.md) is still necessary. In particular the
earlier arbitrarily long examples with essential rows all start with
an origin crossing. The theorem imposes a necessary condition on
any example of a nontrivial bounded spectrum.

[origin.mjs](origin.mjs) saturated five finite column sets and checked
143,290 input/output pairs. Of 42,496 cut-zero hits, 8,553 had no
origin hit. Each of these had a single axis that worked at heights
1, 2, 7 and 1,009. This is an independent finite experiment. The
unbounded quantifiers and the declarative conclusion come from the
Rocq proofs. See [verification](REPLAY.md).
