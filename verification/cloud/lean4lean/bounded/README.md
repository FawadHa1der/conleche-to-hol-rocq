# Universal computation with a proper selector spectrum

**The first bounded case is settled for the two-constructor family.**
Take the [dependent recursor](../dependent/Elimination.v) whose motive
lands in Sort 1. One declaration starting at the empty environment gives
a LeanPort `VEnvDeclsWF` history with all of the following properties.

* Every closed untyped lambda term, annotated uniformly with ⊥,
  inhabits **every proposition** in every well-formed context.
* The identity and Ω agree declaratively at any proposition. One is
  already a weak-head normal form. The other never reaches one.
* A type has a unique universe up to level equivalence. Sorts remain
  distinct from products. In particular, total collapse fails.
* The Church selectors agree exactly at numerical ranks **0 and 1**.
  At an arbitrary scoped level u they agree exactly when every valuation
  of u is at most one.
* Domain cancellation of products fails even for closed propositions.

[Separation.v](Separation.v) proves the existence theorem
`first_bounded_history`, the conjunction `bounded_separation` and
the level classification `exact_cutoff`. The last two work at every
motive level equivalent to one, including expressions with parameters.
All judgments concern the [pinned Rocq port](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79).
Whether an executable kernel would admit such an inductive block is a
separate question. This gives no inconsistency claim about Lean.

## How can proof irrelevance stop at one?

Let S(i) mean equality of the two functions picking the first and second
elements of a type in Sort i. The earlier [spectrum theorem](../dependent/spectrum/)
shows these ranks form an initial segment. The recursor equations and
proof irrelevance for its two inputs force S(1). To bound the segment
from above we must show that the equations still admit a distinction.

1. In the [pointed model](../dependent/SepCode.v), every rank-zero
   code decodes to the full relation. No such code has a sort head.
   Hence the semantic universe of propositions relates any two of
   its members. For each rank-one code the decoded relation is thin,
   meaning any two related pairs can exchange endpoints. The product
   case follows fibre by fibre. This proves validity of the rank-one
   selector equation. [LowRank.v](LowRank.v) establishes soundness
   for the environment containing just that extra equation. The
   proof uses the original universe operation, including imax.
2. [TransferRule.v](TransferRule.v) adds the four constant signatures
   to this model's theory. Both recursor equations are already
   derivable there. The call and the branch inhabit the same motive
   fibre, whose elements agree by erasure. Abstracting the three
   arguments gives each equation. This embeds the original derivations
   into the enlarged theory. Fresh constants can then be interpreted
   as variables in a longer context. The model handles open contexts.
3. [RankTransfer.v](RankTransfer.v) handles two typings of the same
   expression simultaneously. It takes the union of both graphs of
   constant instances and the context graph so both derivations
   translate the common expression identically.
4. If S(2) held, Prop and Π _ : Prop, Prop would agree as members of
   Sort 1. Their different heads contradict the model. Conversely,
   S(1) equates Π _ : Prop, ⊥ and Π _ : ⊥, ⊥ because both are propositions.
   Cancelling their domains would equate a sort with a product.
   This gives the explicit failed cancellation in `low_probe`.

## Computation and its limits

[Universal.v](../arrows/Universal.v) proves universality for any
well-formed environment with S(1). For the two-branch family it also
proves necessity via the earlier identity witness. An arbitrary
assignment of propositions to the leaves of an arrow tree is allowed,
including open propositions. [Reduction.v](../arrows/Reduction.v)
proves compatibility with substitution. [WeakHead.v](../arrows/WeakHead.v)
proves that every parallel reduction path on the image corresponds to a
sequence of ordinary beta steps, and conversely. Weak-head steps match
one for one. Arbitrary pattern rules are allowed because the entire image
is constant-free, including the annotations.

[Scope.v](../arrows/Scope.v) decodes the image. [Image.v](../arrows/Image.v)
relates decoding to typability in contexts of bottom assumptions and proves
preservation at proposition types on this image. It requires no general
subject reduction theorem for arbitrary declarations.

[Diagonal.v](../arrows/Diagonal.v) proves a limitation of programs
internal to this system. Suppose h, itself at proposition P, returns
literal Church booleans deciding whether p applied to the code of x
reaches weak-head normal form, for every p and x at P. Form

```text
D = λ q : ⊥, h q q Ω I
```

D also has type P. On its own code the true answer sends it to Ω and
the false answer sends it to I. Either answer contradicts correctness.
The theorem `no_decider` quantifies over any quotation function and
uses empty-pattern weak-head reduction. The related `no_flip` allows
any pattern relation under an explicit behavioral contract. These
results concern an internal term with the specified interface. They
do not quantify over all external algorithms deciding derivability.

The [comparison and preservation theorems](../comparison/README.md)
reduce the spectrum problem to one additional equation with no constants.
They also give a single raw beta step outside the compiled image that
fails to preserve its type in the rank-one case.

## Replay

From the repository root, with Rocq 9.3.1 and Stdlib 9.2.0, use an
unused destination and a LeanPort checkout at the revision above.

```sh
d=verification/cloud/lean4lean
python3 -B "$d/bounded/replay.py" /path/to/leanport /path/to/new-build
python3 -B "$d/bounded/review.py" --lean-root /path/to/leanport
python3 -B "$d/dependent/review_all.py" --git --lean-root /path/to/leanport
```

The first command compiles sources and invokes the recursive checker.
The next two inspect [archived evidence](../../evidence/lean4lean-bounded-v1/)
and the earlier four audits. The new replay has its own source manifest
and uses a different toolchain from the previous 9.2.0 audits.
See [continuation notes](CONTINUE.md) for the remaining questions.
`full_port_complete=false` and `proof_acceptance=false`.
