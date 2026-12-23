# Dependent observers and Lean4Lean injectivity

**All four fields of the pinned Rocq record are proved in the empty
environment.** LeanPort's existing preservation theorem now gives all
four for every pure environment. For arbitrary declarative histories the
universal statement is false. We give a family of dependent recursors
for which the dividing line can be decided by a single universe evaluation.

[Continuation notes](CONTINUE.md) · [Searchable theorem index](index.html) · [Proof guide](PROOF.md) · [Applications](APPLICATIONS.md) ·
[Collapse tests](collapse/README.md) · [Selector spectrum](spectrum/README.md) ·
[Isolated audit](../../evidence/lean4lean-injectivity-v1/README.md) ·
[The LeanPort record][record] · [Previous model experiment](../README.md)

## What is proved

The following are the statements of [Joint.Injectivity](Injectivity.v).
The bare names on the right come from the unmodified LeanPort sources.

```coq
Theorem empty_injectivity : DefEqInjectivity venv_empty.
Theorem pure_injectivity E : VEnvPureWF E -> DefEqInjectivity E.
```

The empty environment has no global constants or extra equations. **Its
local contexts can be arbitrary well-formed dependent telescopes**, even
ones with an assumption of falsehood. The judgments include universes,
impredicative Prop, dependent products, variables, applications, lambdas,
β, η, conversion and proof irrelevance. The result quantifies over arbitrary
numbers of universe parameters. There is no restriction to a grammar
of endpoints, a conversion algorithm or a fuel bound.

| Scope | Result | Source |
|---|---|---|
| Empty globals | Sort injection, stratified Π cancellation, sort/Π separation, two-way arbitrary-cut weakening | [Injectivity](Injectivity.v) |
| Pure globals | Same record after well-formed constant and ordinary definition steps | [LeanPort preservation][preserve] |
| Scheduled declaration histories | Same record given a schedule of fresh constants, ordinary definitions and already derivable equations | [PureMoreTrace](PureMoreTrace.v), [strict extension](PureMoreWitness.v) |
| Finite cyclic aliases with a shared signature | Transfer via one opaque representative per undirected component and definitions for its other names | [PureMoreAliases](PureMoreAliases.v) |
| The Eq and quotient example | Fields one and three | [PullFields](PullFields.v) |
| Every `VEnvWF` or every `VEnvTraceWF` | Refuted. The predicates have the same extension here | [TraceBoundary](TraceBoundary.v) |

The isolated [recursive check](../../evidence/lean4lean-injectivity-v1/README.md)
covers 19 imported LeanPort modules and 74 local proof modules. It found
no axioms or unsafe kernel assumptions. No con-leche library or set-theory
parameter enters that proof. Some applications below explicitly quantify
over models. A check that a theorem has no global assumptions still leaves
all hypotheses in its statement.

## What became of the double predicate?

The [original construction](../Continuation.v) uses

```text
observe(A, B) = Π x : A, ((B(x) → Prop) → Prop).
```

In the set model, if A is empty, looking at fibres over actual elements
cannot recover B. This limitation remains. The new proof changes the
observation. It tracks *typed syntax in an extended context*. There is
always a variable `x : A` in that context, even when A has no closed
inhabitant. No semantic point needs to be converted into a source term.

[`double_pure`](Double.v) proves, for any pure environment and well-formed Γ,

```text
Γ ⊢ observe(A, B) ≡ observe(C, D) at some common type
    ↔
Γ ⊢ (Π x : A, B(x)) ≡ (Π x : C, D(x)) at some common type.
```

Both are equivalent to equality of the domains at a sort and of the
fibres at a sort in Γ, x : A. The observer can change universe. The proof
of injectivity comes first. Cancellation of the two predicate binders
is then a corollary. The [classifier](Heterogeneous.v) goes further and
recovers the *entire typed judgment* from one comparison of propositions.

## Where the general theorem fails

LeanPort already [refutes unrestricted well-formedness][bad]. Requiring a
history appears stronger. In the pinned [inductive declaration relation][decl]
a typed equation can be the only entry in a block of iota rules.
[`trace_exact`](TraceBoundary.v) translates each such step into a declaration.
Requiring a constructor still allows the Eq example with a foreign rule.
Even requiring two different constructor patterns cannot suffice when
proof irrelevance makes their arguments definitionally equal
([ProofBranches](ProofBranches.v)).

A sharper test uses one block with **only the two expected branch
computations**. For any scoped level expression v with U parameters,
[Elimination](Elimination.v) constructs the following signatures and
checks the closed lambda abstractions of both equations.

```text
B : Prop                 L R : B
rec : Π (P : B → Sort v), P L → P R → Π b : B, P b
rec P l r L ≡ l          rec P l r R ≡ r
```

Write E for the successful addition of this block to the empty
environment. [`elimination_family`](EliminationExact.v) proves existence
of such a one-step history for every scoped v. These four tests agree.

| Test | Statement |
|---|---|
| Structural | `DefEqInjectivity E` |
| Semantic | v evaluates to zero for every universe assignment |
| Executable | `vlevel_eval (repeat 1 U) v = 0` |
| One closed typing | With `⊥ = Π P : Prop, P`, the identity `λ x : ⊥, x` **cannot** be typed at `⊥` in zero universe parameters |

See [EliminationExact](EliminationExact.v), [ErasedRank](ErasedRank.v)
and [EliminationWitness](EliminationWitness.v). The last test excludes
one particular term. It makes no claim that every proof of bottom is
impossible in every injective environment. Pure axioms can postulate bottom.

**Why it works.** In context `P, l : P L, r : P R`, proof irrelevance gives
`L ≡ R`. Apply the two closed computation equations at the three fresh
arguments. Congruence of the recursor and conversion along `P R ≡ P L`
give `l ≡ r : P L`. Taking a constant motive now makes *every* two
inhabitants of each type at that rank equal.

At a positive specialization `n+1`, take `X : Sort n`. The types
`Π _ : Prop, X` and `Π _ : (Prop → Prop), X` both inhabit `Sort n`
because `imax(1,n) = n` even when n is zero. Erasure equates them.
Cancelling their domains equates a sort with a product. Conversely, at
level zero the closed rules already follow from proof irrelevance and
the constants can be added safely. The all-ones test decides universal
zero for this level language. It does **not** decide arbitrary equality.

The closed witness is independent of v and U. Erasure at level one equates
all propositions. At higher levels, first equate two constant functions
into Prop with a suitably large inhabited domain, then apply them at
one point. Now `⊥ → ⊥` converts to `⊥`. In the other direction, uniqueness
of typing and product cancellation would equate `⊥` and `Prop` as the
domains of those two products. This violates head separation.

## One fixed comparison and the stronger collapse test

Write K(v) and K′(v) for the two projections that return respectively
x and y from `X : Sort v, x : X, y : X`. In **any** well-formed E,
[GenericRank](collapse/GenericRank.v) shows their equality at some
common type is equivalent to scope of v and proof irrelevance at
every instance of v. The numerical levels with this property form
an [initial segment](spectrum/README.md). For the recursor family,
injectivity holds exactly when K(1) and K′(1) are distinct.

With a free universe parameter u the same construction detects
complete collapse. [CollapseTest](collapse/CollapseTest.v)
shows that K(u) ≡ K′(u) is equivalent to `Sort u : Prop` and to the
complete collapse of typing and equality down to scope, well-scoped
levels and constant lookup with the right arity. This holds in every
well-formed environment. [Unbounded](collapse/Unbounded.v) derives it
for the two-branch recursor at every unbounded motive level. For a
fixed positive motive we establish the bad typing and failure of
injectivity. The [rank-one separation](../bounded/README.md) rules out
complete collapse for a motive constantly one. Higher fixed positive
ranks remain open.

## Relation to Lean, trust and replay

LeanPort here means [the Rocq port at 5aaf5789][port]. Compare the three
source statements in [Injectivity.lean][lean3] and the reverse direction
in [UniqueTyping.lean][lean4]. The original Lean [environment definition][env]
delegates inductive admission to [Inductive.lean][ind], where the two
definitions are unfinished at that revision. This work leaves those Lean
files unchanged. There is no checked translation of the Rocq proofs back to
Lean here. The negative examples concern the pinned declarative predicate.
They establish no acceptance by a production Lean kernel or by an executable
admission procedure.

## Review the evidence

The [offline index](index.html) has 1,158 distinct named queries. Download
the file and open locally to search by name or audit. Links open the source
at a fixed revision on GitHub. Run `python3 -B make_index.py --check` and
`node test_index.cjs` from this directory to check generation, links and
control handlers.

| Fresh build | Libraries | Closed queries | Contents |
|---|---:|---:|---|
| [Injectivity](../../evidence/lean4lean-injectivity-v1/README.md) | 93 | 262 | Structural theorem and pure preservation |
| [Observers](../../evidence/lean4lean-observers-v1/README.md) | 360 | 1,116 | Applications in both Rocq projects through the monomorphic witness |
| [Collapse](../../evidence/lean4lean-collapse-v1/README.md) | 107 | 358 | Structural theorem, recursors and generic collapse tests |
| [Spectrum](../../evidence/lean4lean-spectrum-v1/README.md) | 108 | 367 | Collapse replay plus the initial segment law |

The four audits overlap. Their union contains 65 LeanPort, 26 ConLeche
and 273 Joint libraries. This covers all 242 local Rocq files in this
directory and its subdirectories. The other 31 Joint sources are from
the earlier comparison. Each isolated audit excludes ConLeche.

Run the combined integrity check from the repository root with Python 3.10+
and no prover. It checks the manifests, command archives, summaries and
local coverage. Add `--lean-root /path/to/lean4lean-to-rocq-hol` to
verify external bytes. Add `--git` with that option for Git tree checks
when both repositories have the pinned commits. For a source export,
`--git --lean-tree /path/to/tree.json` accepts the recursive GitHub tree
at the pinned LeanPort commit in place of its Git directory. This last
option trusts the provenance of the supplied tree.

```sh
python3 -B verification/cloud/lean4lean/dependent/review_all.py
```

The following fresh replays require the [recorded Linux environment](../../CONTINUE.md#rebuild-the-proof-environment)
with Rocq 9.2.0 and OCaml 5.4.1. The drivers check the complete pinned
binary and library digests, so matching version strings alone may be
insufficient. The default prefix is
`/workspace/.proof-native/opam/conleche-linux`. Use `--prefix` for
a matching installation elsewhere.

For the structural theorem alone use the [isolated driver](core/README.md).
For the larger comparison run the following from the repository root
with the pinned Linux toolchain and a fresh destination.

```sh
python3 -B verification/cloud/lean4lean/dependent/check.py /path/to/lean4lean-to-rocq-hol /path/to/new-build
```

[Comparison audit](../../evidence/lean4lean-observers-v1/README.md) ·
[Collapse audit](../../evidence/lean4lean-collapse-v1/README.md) ·
[Spectrum audit](../../evidence/lean4lean-spectrum-v1/README.md) ·
[Manifest](pins.json) · [Driver](check.py) · [License](../LeanPort-LICENSE) ·
[Notice](../LeanPort-NOTICE). All results here are separate from the paused
end-to-end con-leche and con-agua audit. Both release flags remain false.

[record]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/PatternConfluence.v#L650-L673
[preserve]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/InjectivityPreservation.v#L2984-L3032
[bad]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/InjectivityPreservation.v#L42-L68
[decl]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/EnvDeclTheory.v#L1310-L1349
[port]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq
[lean3]: https://github.com/digama0/lean4lean/blob/8223d223ed98661882e95d9d6a7126df7097cd76/Lean4Lean/Theory/Typing/Injectivity.lean#L11-L34
[lean4]: https://github.com/digama0/lean4lean/blob/8223d223ed98661882e95d9d6a7126df7097cd76/Lean4Lean/Theory/Typing/UniqueTyping.lean#L172-L174
[env]: https://github.com/digama0/lean4lean/blob/8223d223ed98661882e95d9d6a7126df7097cd76/Lean4Lean/Theory/Typing/Env.lean
[ind]: https://github.com/digama0/lean4lean/blob/8223d223ed98661882e95d9d6a7126df7097cd76/Lean4Lean/Theory/Inductive.lean
