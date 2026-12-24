# An unbounded fuel gap from reducibility hints

[LazyLadder.run](LazyLadder.v) gives two sequences of ordinary safe
definitions with identical names, bodies and types. Only the
reducibility hints on the aliases differ. For i ≥ 0 define

    V₀       = Prop
    Vⱼ₊₁     : Sort 1 := Vⱼ         for 0 ≤ j ≤ i
    identity : Vᵢ₊₁ → Vᵢ := λ x : Vᵢ₊₁, x

The inferred codomain of the identity is Vᵢ₊₁. The checker therefore
compares two aliases one unfolding apart under a binder.

| Hint for alias j | Lazy rounds | Least checked comparison fuel | Least public batch fuel |
|---|---:|---:|---:|
| HintRegular j | 2 | 4 | 5 |
| HintAbbrev throughout | i+2 | max(4, i+2) | max(5, i+3) |

For i > 0 the higher regular hint selects just the newest side. The
next round recognizes equality. For i = 0 both policies select both
sides, and only V₁ unfolds because V₀ is already Prop.
With equal abbreviation hints both sides move
together until the earlier one reaches Prop. [LazyHints](LazyHints.v)
proves the exact side choices. [LazyCost](LazyCost.v) follows the
actual lazy loop, including the final comparison and the preceding
checks. [LazyLadder.separation](LazyLadder.v) proves the resulting
gap is unbounded. For i = 10, the regular batch succeeds at 5. The
abbreviation batch declines at 12 and succeeds at 13.
These thresholds measure checker fuel. They do not bound elapsed
time or the total number of operations across declarations.

[LazyLadder.invariant](LazyLadder.v) proves admission and a certified,
rebuilt, sound history of length i+2 at every sufficient budget.
The declarations use no axiom inputs.

## Extending preparation

[LazyCompare](LazyCompare.v) predicts successful comparisons by
following the hint policy and reducing the chosen heads. It checks
the other early exits before taking a lazy step. [LazyInfer](LazyInfer.v)
and [LazyAdmit](LazyAdmit.v) transport that prediction through
internal applications, signatures and declaration bodies.
[LazyBatch.improves](LazyBatch.v) retains every previous successful
positive preparation at the same checker and sweep budgets and with
the same output. [certified_batch](LazyBatch.v) applies to arbitrary
certified chunk prefixes. [MixedStream](MixedStream.v) adds a public
reduction theorem when the prefix is in the mixed fragment.

For the earlier [binder family](THRESHOLD.md), [LazyThreshold](LazyThreshold.v)
proves comparison success iff the new route succeeds. [LazyFamily.optimal](LazyFamily.v)
proves preparation iff admission for any positive sweep budget and
public fuel n+2, throughout the family, including the opposite selector.
The previous preparation failed every matching example with positive
alias depth, even with arbitrarily large budgets.

[LazyChecks](LazyChecks.v) tests comparisons inside an application
and supplies a remaining counterexample. A beta step exposes products
whose bodies require lazy unfolding. One semantic sweep agrees and
the real checker admits the theorem at 12. Preparation with one sweep
and the corresponding checker budget returns None. A proposed next
step is to re-enter comparison at the exposed products using the
original predecessor depth of the checker. This partial procedure
only justifies its successful predictions in general.

[Replay instructions](REPLAY.md). Both project flags remain false.
