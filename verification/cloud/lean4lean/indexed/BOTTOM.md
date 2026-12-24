# The original bottom leaf in LeanPort

The [article](../arrows/README.md) starts with ⊥ = ∀ X : Prop, X.
Use this literal product for every atom, including in arbitrary
finite arrow annotations. The program grammar has variables,
annotated lambdas and applications. [BottomView](BottomView.v)
identifies its executable translation with `emit bottom`.
In particular ⊥ contains no reference to an environment entry.

## A total decision procedure for the ordinary fragment

[BottomProgram](BottomProgram.v) applies to any VEnvWF environment
with DefEqInjectivity, at any semantic universe arity. In an open
context of translated assumptions, source synthesis with all labels
equal decides exactly which programs have a declarative type.
A successful synthesis determines every such type up to conversion.
Equality at some common type is exactly agreement of the two
successful syntheses. The argument uses proof irrelevance only
after recovering a common proposition.

The key inversion concerns a variable of type ⊥. The syntactic
product is visible. Application would require the argument to
have type Prop, whereas every synthesized type is a product.
[BottomWorld.not_sort](BottomWorld.v) rules out this conversion.
[BottomNormal](BottomNormal.v) connects the reader, proves
weak-head termination of typable programs in matching assumption
slots, and preserves synthesis and declarative equality at every
result type on success.

[BottomPublic](BottomPublic.v) gives iff statements for public
`infer`, `check` and `check_defeq`. Success requires exactly the
corresponding declarative judgment and enough fuel. The public
calls use the empty universe parameter list. Their executable
environment is arbitrary and independent of the declarative one.
[BottomInfer](BottomInfer.v), [BottomCheck](BottomCheck.v) and
[BottomDecision](BottomDecision.v) also determine rejection versus
timeout for every input, including loose variables and ill-typed
applications. The executable formulas need no semantic hypotheses.

In particular the universal typing argument under selector collapse
has a precise boundary. Even in an executable environment associated
with a bad declarative example these calls on the original syntax
have the very same answers. The correspondence above assumes
injectivity. [Universal](../arrows/Universal.v) addresses the separate
question of universal declarative typing in the two-branch family.

## Five measurable thresholds

Take Iₐ = λ x : a, x, X = Iₐ Iₐ and Y = I_(a→a) Iₐ.
Both applications reduce to Iₐ at public WHNF fuel two.
Let L and R count edges to the leftmost and rightmost leaves of a.
Write C for [the exact type comparison cost](BottomCompare.v).
Each threshold is the **first non-timeout** and the result then stays
fixed as fuel increases.

| Observation | Threshold | Result |
|---|---:|---|
| Infer X | i = 6 + L | TypeMismatch |
| Raw equality X, Iₐ | p = max(i, 2+R) | false |
| Raw equality Iₐ, X | q = max(i−1, 3+R) | false |
| Infer Y | n = 1 + C(a→a, a→a) | a → a |
| Checked equality Y, Iₐ in either order | j = max(n, 3+R) | success |

[BottomSelfPublic](BottomSelfPublic.v) also proves rejection of X
against every translated header. [BottomSelfRaw](BottomSelfRaw.v)
and [BottomRepair](BottomRepair.v) distinguish raw conversion of an
ill-typed expression from the public result for the repaired pair.

[BottomSelfObserve.two_tests](BottomSelfObserve.v) proves that the
possible pairs (i,j) are exactly

    (6,3)  or  i ≥ 7, j ≥ 4 and i ≤ j+66.

Every pair has a finite tree witness. Repair can succeed up to 66
units earlier and arbitrarily later. For the full five observations
[BottomSelfJoint](BottomSelfJoint.v) gives the following complete
criterion on (L,R,n). A leaf gives (0,0,2). Otherwise both depths
must be positive and one row must apply.

| n | Further conditions |
|---|---|
| 2 | L+R ≤ 32 |
| 3 | 3 ≤ L+R ≤ 64 |
| ≥ 4 | L+R ≥ 3 and max(L,R) ≤ n+60 |

The two thresholds come from the 256-node alpha test. A bottom tree
with s forks costs 4s+3 nodes. The doubled annotation first exceeds
the allowance at s = 32. The tree itself first exceeds it at s = 64.
The compressed data i, n and z = min(q,j) recover all five numbers
by p = max(i,z−1), q = max(i−1,z), j = max(n,z).

## Where the fuel goes

In [BottomCross](BottomCross.v), Prop on the left versus a translated
type a costs four. Reversing the comparison costs 3+R(a).
Every leaf has a product head. When an applied function has type ⊥,
[BottomCost](BottomCost.v) therefore examines the argument first.
An argument failure can precede the domain mismatch. In a product
comparison, a failed domain test prevents descent into the codomain.

For two programs typed at the same a, [BottomRaw](BottomRaw.v)
charges one on a successful bounded alpha test. Failing that, two
lambdas at type x → y cost one plus the maximum of C(x,x) and the
body cost at y. The remaining case costs

    1 + max(2, 1+R(a), C(a,a)).

The extra unit inside the maximum comes from the final imax 1 0
in [universe normalization](BottomLevel.v). It changes composition.
[BottomRawChecked.path](BottomRawChecked.v) turns any nonempty
finite path of public successes at fuel f into one direct success
at f+1. [BottomRawLimit.sharp](BottomRawLimit.v) gives closed
two-edge counterexamples to f itself for every f ≥ 3. Raw paths
require the common-type premise. Compare the [two-unit bound](FLIP.md)
for indexed leaves.

## Evidence and scope

[Admission](HORIZON.md) includes batches mixing both interpretations.
`node indexed/bottom.mjs --check` tested 38,809 ordered type pairs
and 25,648 program cases. The generated finite Rocq controls include
all 197 trees through six forks, the alpha boundaries, selectors,
omega and a discarded divergent argument. These checks are separate
from the [recursive proof inventories](REPLAY.md). There is no claim
of a decision procedure for arbitrary Lean expressions or admission
of a collapsing family.
