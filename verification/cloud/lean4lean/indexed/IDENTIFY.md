# How many evaluations determine an entire universe level?

A hidden universe expression e is well scoped on U parameters. An
oracle answers a finite list of natural numbers with `vlevel_eval`
at that valuation. An omitted coordinate is zero. Identification
means recovering all future answers, including on arbitrary larger
valuations. Equivalent expressions have the same target. There is
no bound on successor depth.

Write c for e at the all-ones valuation. The minimax number of
questions, allowing arbitrary deterministic adaptation, is

    N(U) = 2^U + U · 2^(U−1).

Here N(0) = 1. For U > 0, among globally correct learners, the least
coordinate ceiling on each class with actual all-ones value c is
**c + 1**. The learner is not given c in advance. At U = 0 the empty
query suffices. Both minima hold simultaneously.

| Task | Minimum worst-case evaluations | Rounds sufficient | What sets c |
|---|---:|---:|---|
| Identify an unknown level | N(U) | Two | Hidden level |
| Compare to a specified reference, worst case over references | N(U) | One | Public reference |

For comparison the lower bound already holds on one explicit
reference at each arity. A particular easy reference may need less.
See [WinnerExact](WinnerExact.v), [WinnerHeight](WinnerHeight.v) and
[WinnerHeightReference](WinnerHeightReference.v).

## A two-batch learner

1. Ask the all-ones question once and call the result c.
2. For each binary support s, ask for the value h on s itself unless
   already known. For each enabled coordinate i also ask at s with
   i raised to c + 1. Subtract c from this last reply with truncation
   at zero. The result is the [charge](SUPPORT.md) of i on s.

These questions are fixed as soon as c is known. Each coordinate is
enabled in exactly half the supports. The initial question is
reused, giving exactly N(U) questions including any repetitions
when c = 0. To answer a new valuation x,
choose its support. Start with h and take the maximum with
x(i) + charge(i) − 1 for every positive charge. The proof uses
h ≤ c and the fact that only the raised coordinate can drive an
answer above c. See [WinnerHeightBatch](WinnerHeightBatch.v).

For example, with two parameters and e = imax(x,y), c = 1.
On support (1,0), raising x to two still gives zero. On (1,1),
raising either coordinate to two gives two. The learner therefore
returns zero on (8,0) and eight on (8,1). It used eight questions
in total to recover all four supports and their charges.

## Why the first question matters

[WinnerHeightFirst](WinnerHeightFirst.v) proves that any successful
two-batch learner with positive arity must include a full-support
valuation in the first batch. Otherwise a nested imax guard can
hide an arbitrary constant while leaving all first replies unchanged.
The second batch would already be fixed, with finite maximum height.
Choose a constant C above that height. Replacing C by max(C, x₀ + 1)
under the guard changes no observed answer but eventually changes the
function. The successor lets the new term exceed the guard's own
contribution from x₀. This also rules out any finite nonadaptive list for full
identification.

At optimal height, the first batch must fit the zero function and
therefore has no coordinate above one. A full-support first query
must then be exactly all ones on the declared parameters. More
generally, a constant c and max(c,x₀) agree whenever x₀ ≤ c. The
constant transcript must contain a higher question. These arguments
give the pointwise height lower bound even with extra queries.

With a public reference the successful path can be computed offline.
Query the unknown level on that list in one batch. Agreement on every
answer forces the same path as the reference and hence the same
decision. The test has no adaptive dependency on the hidden replies.

## The matching lower bound

The [winner construction](WINNER.md) can isolate one positive
coordinate per support. For identification we also need a separate
indistinguishable alternative for each support's constant floor.

[WinnerFloor](WinnerFloor.v) appends one permanent slot of value two
by actual universe substitution, with no new free parameter. Every
support of the original U variables lifts to one containing that slot.
Retain *all* masks containing it, including the full mask. There
are two types of edits.

* The constant slot wins if all enabled ordinary coordinates are
  one. This produces one witness for every support, including empty.
* Each enabled ordinary coordinate wins if raised to three with the
  others left at one. This gives U · 2^(U−1) more witnesses.

An arbitrary valuation detects at most one edit. A comparison against
the fixed unedited expression must detect all of them on its positive
path. [WinnerExact.lower](WinnerExact.v) proves this for machines.
Any identification procedure can simulate that comparison using
its reconstructed answers. `identify_lower` makes this reduction
without assuming decidable equality on the learner's result type.
The proof of `identify_upper` returns an actual evaluator. The bounds
also transfer to [public sort checking](COMPARISON.md).

The independent `winner.mjs` enumeration with the extra slot tried
3,906 valuations at arities zero through five. The counts of distinct
detectable edits were 1, 3, 8, 20, 48 and 112. No counting argument
in the proof relies on that search.
