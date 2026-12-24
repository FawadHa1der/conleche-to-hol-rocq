# One output evaluation can reveal at most one assignment

A declarative shared block has a single recursor with a known input
level u. Its output v is hidden. A query supplies any list of natural
numbers and returns the full numerical value of v. Each query may
depend on every previous answer. Missing coordinates default to zero.
The two decisions studied here are selector equality at **rank two**
and **total collapse**. Their answers happen to coincide on this family.

For every d ≥ 0 there is such an input at arity U = 2d + 1 with
successor depth zero. Even if the output is promised to have depth
exactly one, either decision needs **at least 2^d queries** in the
worst case. This holds for deterministic adaptive strategies with
unrestricted query height. The lower bound already holds on a family
of 2^d + 1 possible outputs. On that family the minimum is exactly
2^d calls and coordinate ceiling two, attained together.

[SparseQueries.unrestricted and exact_cost](SparseQueries.v) prove
these bounds. On enlarging the family to all depth-one outputs, the [sharp
minima](SPARSE-OPTIMUM.md) become 2^d + 2 for rank two and
2^d + 1 for total collapse when d ≥ 1. The lower
bound concerns evaluation access. It does not bound the complexity
of examining the syntax, and says nothing about executable admission
of these recursors.

## Hiding every partial answer

Use the [CNF construction](CNF.md) with signal t and two slots
pᵢ and nᵢ for each Boolean variable. Let u be the maximum of zero
and all penalties

```text
max(pᵢ, nᵢ, imax(imax(t, pᵢ), nᵢ)).
```

For a word w of d bits, take one singleton clause per bit, picking pᵢ
for true and nᵢ for false. Pass the signal through the clauses with
`imax` to get g(w). Consider the following two output forms.

```text
baseline      v₀ = max(1, u)
alternative   v(w) = max(v₀, g(w))
```

The baseline reaches one, then stops. It cannot cross cut one.
For the alternative, set exactly the chosen slots to one, and every
other slot to zero. The input stays at most one for any signal. The
output passes the signal. This crosses every positive cut and yields
unbounded escape. [SparseGate.below and above](SparseGate.v) use the
checked spectrum of the actual one-row declarative world.

Including u in both outputs is essential to this argument. Without it,
a conflicting assignment can disclose several words at once. For one
bit, take t = 2 and both slots equal to one. Both guarded signals equal
two. Here the input is already two, so both alternatives agree with
the baseline.

## Why adaptivity does not help

An alternative differing from the baseline must have g(w) > u.
[SharedCNF.extract](SharedCNF.v) then proves that the assignment
read from the positive slots satisfies every singleton clause. It
is precisely w. Thus **at most one word** can be distinguished by
any particular query, including a query on large, non-Boolean ranks.

Run a solver on the baseline. For each alternative with a different
decision there must be a first different answer on this same
transcript. Otherwise the solver asks the same questions and returns
the same result. Decoding all transcript queries must therefore cover
the list of 2^d distinct words. The proof counts those words without
assuming that the solver fixes its queries in advance.

Conversely, ask every word's canonical valuation at signal two. The
baseline always gives one, and each alternative exceeds one on its
own valuation. A coordinate ceiling of one loses the distinction
entirely, regardless of the number of queries.

Compare the [linear cost with a regular output promise](BOTH-TOTAL.md).
The hidden-output model here allows arbitrary `imax` guards. Testing
whether a level is regular is a separate [recognition problem](UNARY.md).

## Finite controls

`node indexed/sparse.mjs --check` independently evaluates 458,929
valuations for d from zero through five, making 10,006,834 comparisons.
Only 446 valuations distinguished an alternative and none disclosed
two. Omitting the input copy allowed 406,587 valuations to pass more
than one signal above the floor. These counts are experimental.

An open problem is the best dependence on U for arbitrary depth-one
outputs. The proof uses two slots per bit. Try replacing the pairs by
fixed-size subsets of slots and putting a penalty for enabling too
many slots in u. Account for the size of that penalty when comparing
it to the linear-size construction here.
