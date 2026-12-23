# Which universes admit proof irrelevance?

[Source](Spectrum.v) · [Collapse criterion](../collapse/README.md) ·
[Injectivity guide](../README.md) · [Evidence](../../../evidence/lean4lean-spectrum-v1/README.md) · [Manifest](pins.json)

For a well-formed E, write S(v) for equality at some common type
between `λ X : Sort v, λ x y : X, x` and `λ X : Sort v, λ x y : X, y`
in the empty term context. Write S(n) for the zero-parameter test
at the literal numeral n. All results in this file use LeanPort's own
declarative judgments.

* `ceiling` computes either a numeral n or `None`. The first case means
  the level evaluates to n at every valuation. The second means that
  its values are unbounded. In particular there is no bounded nonconstant
  level. For `imax(a,b)` the right operand decides what happens. If it
  is constantly zero, the entire expression vanishes. If it is a positive
  constant, take a maximum. If it is unbounded, it already forces
  unbounded output.
* `selector_spectrum` proves for every scoped v that S(v) reduces to S(n)
  in the constant case and to [complete collapse](../collapse/README.md)
  otherwise. The computation classifies v. It need not decide S(n) in
  an arbitrary E.
* `at_zero` and `downward` show the numerical ranks where the projections
  coincide form an initial segment containing zero. For `0 < k ≤ n` and
  n at least two, compare constant functions on `Sort (n−1)` taking
  values in a given type at level k. Their function type is at level n.
  Apply at `Sort (n−2)`. The remaining cases are immediate.
* `first_positive` says S(1) is equivalent to the existence of **any**
  scoped level v that is not identically zero and satisfies S(v).
  `positive_witness` then gives the monomorphic typing `(λ x : ⊥, x) : ⊥`.
* For the [two-branch recursor family](../Elimination.v), `recursor_one_test`
  proves that the four-field record holds exactly when S(1) fails. The
  test contains no names from the inductive declaration, no motive and
  no free universe parameter.

The last equivalence is specific to that family. In a general well-formed
environment, S(1) suffices to refute injectivity. Its failure alone has
not been shown to guarantee injectivity. A fixed positive motive forces
the erroneous typing above. The [subsequent separation proof](../../bounded/README.md)
rules out total collapse for a motive constantly one. Higher bounded
positive ranks remain open. No converse to the unbounded sufficient
condition for this family is assumed.

To rerun the combined isolated proof, use the [pinned setup](../core/README.md)
and a fresh directory.

```sh
python3 -B verification/cloud/lean4lean/dependent/spectrum/check.py /path/to/lean4lean-to-rocq-hol /path/to/new-build
```
