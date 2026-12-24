# Finding witnesses by testing input guards

A recursor with 100 universe parameters can need just **one** candidate
valuation per query. The relevant number is `g`, the number of distinct
parameters collected by the zero tests of its **input** level. The
search constructs a list of exactly `2^g` candidates. A single list
for a given cut works for *every* well-scoped output of that arity.
Some inputs require a list this long.

The same construction counts satisfying assignments. In one family
with one input guard per Boolean variable, the successful candidates at
cut one correspond one-to-one to the models of a formula. Adding one
tautology per variable gives the same correspondence for the **entire
bounded grid** of valuations.

These are Rocq results for the [shared-level declarative
blocks](SHARED.md). The [finite JavaScript experiment](#independent-experiment)
at the end checks a separate implementation.

## What a witness proves

Each row has a name `n`, arity `D = 1 + K(n)`, input level `u = J(n)`
and motive level `v`. A valuation assigns natural numbers to the same
slots in both levels. Write `h(e)` for the maximum number of successors
on any path through the syntax of `e`. In addition to zero, parameters,
successor and maximum, levels allow

    imax(a,b) = 0 if b = 0, otherwise max(a,b).

For a block satisfying [SharedDecl.valid](SharedDecl.v), the recursor
names are distinct from each other and from the inductive and constructor
names, and both levels of every row are well scoped. Write `H` for
the largest output depth, or zero for an empty block. The [shared
spectrum theorem](SharedSpectrum.v) uses two kinds of witnesses.

| Query | Required comparison at a valuation x | Input budget B for search | Coordinate cap C |
|---|---|---|---|
| Cross cut b | u(x) ≤ b < v(x) | b | b + 1 |
| Escape | u(x) + h(v) < v(x) | 1 + h(u) | 2 + h(u) + h(v) |

Each query may use a different row and valuation. Crossing cuts zero
through `k − 1` makes the two Church selectors definitionally equal
at rank `k`, and conversely. Crossing zero alone already suffices for
the [labelled arrow-tree typing result](SharedProgram.v) with its
scope, proof-slot and leaf hypotheses.

Numerical collapse holds exactly when the block crosses all cuts from
zero through `H` inclusive. Total collapse is numerical collapse together
with escape. Here collapse concerns the legal declarative equality
judgments at zero universe parameters or at all arities, respectively.

## Why one point per mask works

For input `imax(x,y)`, output `x` and cut one, the old grid has nine
points. If the guard `y` is positive then both coordinates must be at
most one. The point `(1,1)` fails. If `y` is zero the input imposes no
bound on `x`. The capped point `(2,0)` succeeds. Trying only positive
coordinates would miss the crossing.

[AffineGuard](AffineGuard.v) computes the parameters used to decide
whether a level is zero. A parameter contributes its index. Zero and
successor contribute none. Maximum uses both subtrees. For `imax` the
right subtree alone determines whether the result is zero. Collect
this support from the right child of **every** input `imax`, including
nested ones, and remove duplicate indices. The resulting `guarded u`
has length `g`. It may include redundant tests, for instance the `y`
in `max(y,z+1)` used as a guard.

A mask marks a subset of these indices as zero. To see completeness,
take any actual valuation with input at most `B` and mark precisely
the tested coordinates that vanish. [AffineBox.greatest](AffineBox.v)
constructs a point for that mask.

1. Set marked coordinates to zero. Start other coordinates at `C`.
2. Follow both children of a maximum. For an `imax` whose right child
   vanishes on the mask, skip both children. Otherwise follow both.
3. Each active occurrence of slot `i` under `k` successors imposes
   `x[i] + k ≤ B`. Intersect its ceiling with `B − k`, using truncated
   subtraction. The implementation computes these minima one
   coordinate at a time.
4. Evaluate the original comparison at the resulting point.

The point still meets the input budget and dominates the original
valuation in each coordinate after clipping at `C`. An unmarked
coordinate may itself become zero. The proof needs agreement on zero
tests for the original valuation only. The final comparison handles
infeasible masks, including impossible constant bounds. The list can
also contain duplicates. At cut zero both masks of `max(x,imax(x,y))`
give `(0,0)`.

All level expressions are monotone in their coordinates, including
outputs with completely different guards. Clipping at `b + 1` preserves
an output above `b`. Thus [AffineBox.complete and leap_corner](AffineBox.v)
cover every crossing. With no input guards there is just one candidate,
even with many output guards.

For escape, a witness may exceed the search budget. Given one, put
`r = u(x)`. Replace each coordinate at most `r` by its minimum with one,
and each larger coordinate by `C`. [SharedLevel.pulsed](SharedLevel.v)
ensures that the new input is at most `B` and the output is at least
`C`. Since `C = B + h(v) + 1`, the dominating point still escapes.
[AffineBox.gap_corner](AffineBox.v) proves this reduction. The checker
uses the actual escape inequality.

## Producing and checking a certificate

[AffineSearch.answer_same](AffineSearch.v) proves agreement with
the old bounded-grid decisions for valid blocks. `search` returns a
zero-based row index and a valuation, or `None`. The verifier checks
the row, exact arity, coordinate cap and actual comparison. It does
not require a mask or a proof that the valuation came from the search.

[AffineCertificate](AffineCertificate.v) supplies three query lists.

* `numbers` requests cuts zero through `H`.
* `total` requests escape first, then those same cuts. A successful
  certificate has exactly `H + 2` tokens.
* `plan` for a query level of finite ceiling `k` requests the first
  `min(k,H+1)` cuts. For an unbounded level it requests `total`.

The checker consumes one token per query and rejects missing or extra
tokens. For valid blocks, `certificate_exact` equates successful
generation with existence of an accepted certificate. The theorems
`numbers_exact`, `total_exact` and `selector_exact` identify those
existence statements with the corresponding declarative properties,
assuming a well-scoped query for the last one. Verification never
enumerates masks. It checks positive evidence only.

## An input that needs all its candidates

Use one signal slot `t` and two slots `pᵢ,nᵢ` per Boolean variable. For
`d` variables the arity is `1 + 2d`. Define

    exclusive(i) = max(pᵢ, imax(pᵢ + 1, nᵢ))
    wall(d)      = max of the exclusive(i) levels, starting at 0.

At cut one, the input bound says exactly `pᵢ + nᵢ ≤ 1` for each pair.
Only `nᵢ` is tested for zero. For each Boolean assignment, make an
output starting at the constant two. For each variable pass the running
value through `imax` guarded by `pᵢ` for true or `nᵢ` for false. Every
selected slot must be positive for the output to exceed one. Two
different assignments therefore require disjoint sets of witnesses.

[AffineSharp.optimal](AffineSharp.v) proves that every list chosen
for this input and cut that works for **all well-scoped outputs** has
length at least `2^d`. The candidate list attains equality. An
algorithm allowed to inspect the particular output before choosing
valuations is outside this lower bound. No running-time lower bound
or machine cost model is claimed.

## Separating the first three cuts

For a formula in conjunctive normal form, let each clause level be
the maximum of its literal slots, starting at zero. Starting with the
signal, guard the running value with each clause level using `imax`.
The final output is the maximum of one and that result. This reuses
the [earlier output encoding](SharedCNF.v) and changes the input to
`wall(d)`.

| Test | Exact condition |
|---|---|
| Cut zero | Always |
| Cut one | The formula is satisfiable |
| Any cut at least two | There is no empty clause |
| Escape | There is no empty clause |

At cut one enabled literals are consistent. At cut two both slots of
each pair may equal one. This activates every nonempty clause while
the signal remains free to grow. An empty clause erases the signal,
and no later clause can exceed the input. For example the unit clauses
`p₀` and `¬p₀` give the profile **yes, no, yes, yes** for cuts zero,
one, two and escape. The missing crossing blocks rank two despite
escape. With the [original signal penalty](CNF.md), escape itself
requires satisfiability, as proved by `original_escape`.

[AffineReduction](AffineReduction.v) proves the table and the
equivalence of satisfiability with rank two, numerical collapse,
total collapse and `HeadPreserves` in this family. Every instance
has a well-formed declarative history, supports labelled programs
and fails `DefEqInjectivity`. Counting parameter indices as node
labels, the two levels use exactly `5 + 7d + 2(c + l)` constructor
nodes for `c` clauses and `l` literal occurrences.

For the formula `(p₀ ∨ ¬p₁) ∧ ¬p₀`, represented by
[SharedSAT.choice](SharedSAT.v), the Rocq VM produced this certificate
for `generate (rank 2) (K 2) (rows choice) (total (rows choice))`.
All three tokens name row zero. The slot order is
`[t,p₀,n₀,p₁,n₁]`.

| Query | Valuation | Input | Output |
|---|---|---:|---:|
| Escape | [4, 1, 2, 1, 2] | 2 | 4 |
| Cut zero | [1, 0, 0, 0, 0] | 0 | 1 |
| Cut one | [2, 0, 1, 0, 1] | 1 | 2 |

## Counting witnesses exactly

At cut one, encode a Boolean assignment by signal two and one enabled
slot in every pair. Such a code is already maximal under the input
budget and coordinate cap. The dominating candidate must equal it.
There are `2^d` distinct codes and exactly that many candidates.
[AffineCount.cube_permutation and parsimonious](AffineCount.v)
prove that the lists coincide up to order, and that filtering by
the crossing test gives exactly the codes of satisfying assignments.

On the whole grid `{0,1,2}^(1+2d)`, a pair can also have both entries
zero. With no clauses and two variables this gives nine successful
valuations for just four Boolean assignments. Add a tautology
`pᵢ ∨ ¬pᵢ` per variable. Its clause guard forces one slot on at a
successful crossing. [AffineGrid.grid_permutation and grid_count](AffineGrid.v)
prove the exact correspondence on the full bounded grid for this
padded formula, including unused variables. The constructor count
becomes `5 + 13d + 2(c + l)` using the original clause and literal
counts. The count concerns valuations with the stated cap and width.
It says nothing about the number of proof terms.

## Independent experiment

Run from `verification/cloud/lean4lean` with Node.js and no packages.

```sh
node indexed/guards.mjs --check
node indexed/guards.mjs
```

[guards.mjs](guards.mjs) compares guard search with direct grids for
7,271 rows. It includes every ordered pair of two-slot expressions
through four syntax nodes per expression, targeted controls,
fixed-seed nested expressions and clause lists. Each row gets four
cuts and an escape test. Across 36,355 queries it checks 46,825
candidate entries against 3,214,095 grid points. In 839 queries a
successful mask exists but the all-unmarked mask misses. In 1,193
queries the direct grid contains a successful escape above the
search budget. The script checks the certificate above and rejects
six altered variants.

Separate checks exercise 255 assignment-specific outputs through
seven variables and all 65,536 sets of clauses over two variables.
All five profile tests agree with the table for every set. Both
candidate counts and padded grid counts agree with direct truth
tables. The unpadded grid overcounts on 942 sets.

These finite tests are experimental evidence. The eight linked Rocq
modules contain 106 named assumption queries. See the [replay
guide](REPLAY.md) for kernel verification. The declarative results do
not establish executable admission of these recursors or complete the
full correspondence and audits. Both `full_port_complete=false` and
`proof_acceptance=false` remain in force.
