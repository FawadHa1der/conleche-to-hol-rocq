# A single judgment detects complete collapse

[Main result](../README.md) · [Tests](CollapseTest.v) ·
[Selector spectrum](../spectrum/README.md) ·
[Isolated evidence](../../../evidence/lean4lean-collapse-v1/README.md)

Fix **any** well-formed LeanPort environment E. Neither injectivity
nor a normalization theorem is required. Say E is *collapsed* when,
in every well-formed Γ, `Γ ⊢ x ≡ y : T` is equivalent to the three
expressions x, y and T each passing [Legal](../CollapseExact.v).
This predicate checks de Bruijn scope, well-scoped levels, and lookup and
universe arity of constants. It imposes no application typing condition.

[CollapseTest](CollapseTest.v) and [Unbounded](Unbounded.v) prove the
following tests equivalent. All displayed terms are closed in term
variables. The letter u denotes one **free universe parameter**.

| Condition | Named result |
|---|---|
| E is collapsed | `collapsed` |
| `⊢ Sort u : Prop` | `sort_test` |
| `⊢ (λ X : Sort u, λ x y : X, x) ≡ (λ X : Sort u, λ x y : X, y)` at some type | `church_test` |
| Every two inhabitants of each type agree at every rank | `collapse_iff_erasure` |
| `⊢ (Π _ : Sort (u+1), Sort u) ≡ (Π _ : Sort (u+1), Prop) : Sort (u+2)` | `flatten_exact` |

Full collapse persists under well-formed environment extensions
(`collapse_monotone`). These are equivalences of derivability predicates.
They supply no general decision algorithm for arbitrary E.

### From the sort to all terms

Instantiate `Sort u : Prop` at `u+2`. The two products in the last row
now inhabit a proposition, so proof irrelevance equates them. In the
opposite direction, a collapsed theory admits the single sort typing.

Why does that product equation suffice? For any A : Sort u take the term

```text
p(A) = (λ _ : Sort (u+1), A) (Sort u).
```

By the product equation the function can return a proposition. By β,
`p(A) ≡ A : Sort u` at its original type. Apply this to Prop itself.
All propositions can be seen as proofs of `p(Prop)` and therefore agree.
Every typed expression can now be transported between arbitrary formed
types via the two views of p. [TraceCollapse](../TraceCollapse.v)
implements these conversions. [CollapseExact](../CollapseExact.v) proves
the converse from Legal by induction on raw expressions. For instance,
in an application retype the operator at a product with the argument's
type as domain.

### From two closed projections to a universe of equalities

[GenericRank](GenericRank.v) starts with `X : Sort v, x : X, y : X ⊢ x ≡ y`.
Simultaneous substitution makes all inhabitants of every type at that
level equal. Universe substitution gives the same property at every
instance. Conversely, specialize to the generic context. To get the
open test from the closed projections even when their common type is
hidden, peel the sequence of conversions after lambda formation.
Variable lookup and conversion show that these two bodies share types.
This lets us apply both sides to a fresh variable without assuming
product cancellation. The analogous test for branches at P L and P R
requires only the base signatures and proof irrelevance of L and R.

At an arbitrary unbounded level v, choose a sufficiently large symbolic
diagonal substitution. [`diagonal_shape`](Unbounded.v) shows that along
positive diagonal inputs t, the unbounded case has shape `max(c,k+t)`.
Substitute `u+c+3` for each parameter. The resulting rank has the form
`d+2` with `d ≥ u+1`. Compare the products in the last row as constant
functions on `Sort (d+1)`. Their common function type lies at exactly
`d+2`. Apply their equality to `Sort d` and β-reduce. This transports
the observation down without any cumulativity rule.

[`one_dependent_recursor`](Unbounded.v) supplies a concrete one-step
declaration trace where all of this occurs. The two iota equations are
exactly the two branches of the dependent recursor in [Elimination](../Elimination.v).
Its motive level is a parameter. Syntactically different constructor
patterns may still represent equal inputs, so their outputs must agree.

### Replay

Use the pinned LeanPort revision and Linux toolchain described in the
[main guide](../README.md). Pick a fresh destination.

```sh
python3 -B verification/cloud/lean4lean/dependent/collapse/check.py /path/to/lean4lean-to-rocq-hol /path/to/new-build
```
