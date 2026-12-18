# What cancellation buys across the two kernels

[Structural proof](PROOF.md) · [Collapse tests](collapse/README.md) ·
[Comparison audit](../../evidence/lean4lean-observers-v1/README.md)

## A closed proposition that remembers its open judgment

Let the input consist of a raw telescope Γ, a proposed type T and an
expression x. Use the following proposition, closing the oldest variable
first. The code performs the lifts under the predicate binder.

```text
C(Γ,T,x) = Π Γ, Π P : T → Prop, P x
```

[`classify_pure_mixed`](NestClassPure.v) holds for every `VEnvPureWF E`.
Even with no typing, length, scope or compatibility assumptions on the
two input triples, it gives exactly

```text
∅ ⊢ C(Γ,T,x) ≡ C(Δ,S,y) at some common type
  ↔  Γ ≡ Δ as dependent telescopes
   ∧ Γ ⊢ T ≡ S at some sort
   ∧ Γ ⊢ x ≡ y : T.
```

The contexts on the right are compared by LeanPort's `VIsDefEqCtx`.
In particular `C(Γ,T,x) : Prop` by itself tests well-formedness of Γ and
typing of x at T. For a concrete dependent example take
`Γ = (A : Sort u, F : A → Sort v, a : A, f : Π b : A, F b)`, `T = F a`
and `x = f a`. The method retains the dependence on a. It does not require
constructing a closed A, a or f.

[Heterogeneous](Heterogeneous.v) explains why the length is recoverable.
Strip the outer products. A remaining extra binder on just one side
would compare a product to the neutral application `P x`. These heads
are disjoint. The now aligned predicate domains expose T and S. The
application has type Prop, so it is a proposition rather than a proof
subject to proof irrelevance. Inverting the neutral spine recovers
equality of its arguments. Reverse weakening removes the extra P binder.
[NestClassSpine](NestClassSpine.v) supplies the corresponding inversion
for pure extensions.

## How little denotation has to remember

Three constructions separate equality of programs, admissibility of
their types and denotation.

1. In the empty environment, [AllProofs](AllProofs.v) compares
   `λ p : C(Γ,T,x), p` with its counterpart at the second classifier.
   Equality at *some* type recovers the same triple of judgments. The
   information sits in the annotation, which must be admitted before
   proof irrelevance can apply.
2. [ConstantTruth](ConstantTruth.v) wraps C as `C → C` or its negation.
   For a fixed choice, comparison still recovers the judgment. Every
   valid positive encoding is provable, and every valid negative encoding
   is refutable. Given a con-leche `SetTheory V`, [OneValue](OneValue.v)
   proves that their translations denote `unitSet` and `empty` respectively,
   and the identity certificates denote `pt`.
3. [NestClassBatch](NestClassBatch.v) checks any two lists of triples
   by typing one identity at the fixed true proposition `⊥ → ⊥`. The
   identity is already in weak-head normal form. A redex in its
   annotation contains all the obligations. Even existence of *any*
   typing is equivalent to pairwise agreement and equal lengths.

### A family both inference systems can distinguish

Put `S₀ = ⊥` and `Sₙ₊₁ = Sₙ → Sₙ`. Let

```text
G(n,m) = (λ _ : (Sₘ → Sₘ), ⊥) (λ x : Sₙ, x)
Q(n,m) = λ z : G(n,m), z.
```

The annotation always reduces to ⊥ in one raw β step. In con-leche the
translated Q is related by raw `DefEq` to `λ z : ⊥, z` for every pair.
With a set model, every translated Q also agrees with that identity
under interpretation, well-denotation and denotation in the
[specified expression contexts](NestClassContext.v), including repeated
holes and occurrences under binders. Yet both kernels admit Q exactly
on the diagonal n = m ([NestClassKernel](NestClassKernel.v)).

For every mode and con-leche environment D, the Rocq implementations
give the following sharper result.

| Operation | Proven outcome |
|---|---|
| Full `infer` below `max(n,m)+7` | Out of fuel |
| Full `infer` from that bound, n ≠ m | `Invalid ParameterMismatch` |
| Full `infer` from that bound, n = m | Exact translated type of the identity at G(n,m) |
| Unchecked `inferIO` from fuel 2 | Predicts the same type for *all* n,m |

See [query_cost](NestClassFuel.v) and [precise_source](NestClassResult.v).
These quantify over one infinite family, not arbitrary applications.
They explain why trusting the unchecked prediction or a denotation
comparison as a formation test would be unsound.

A separate [syntax bridge](NestBridge.v) relates LeanPort equality to
con-leche `DefEq` on products built from sorts and type variables.
It requires `nWF` witnesses, a well-formed source context and a `Pull`
simulation to the empty environment. The plain encoding needs a
tracking target context. The observed encoding uses `ecx`. Both
canonicalize universe leaves before target comparison.

## From a declaration list to one redex

[StrengthQuery](StrengthQuery.v) and [StratTotal](StratTotal.v) give
certified decisions and type synthesis for raw histories from the empty
environment. The data are newest first. Supported entries are `VDAxiom`,
`VDDef`, `VDOpaque` and `VDExample`. A bounded call can run out of fuel.
The convergence theorem justifies the total search. A fast comparison
used inside the algorithm depends on validation of its inputs.

[`compileTyped_exact`](StrengthCompile.v) constructs one closed,
constant-free expression. At the computed universe parameter bound, its
typing at Prop in the empty environment is equivalent to all of the
following conditions.

* Each declaration is supported.
* The list forms a valid LeanPort history ending in an environment E.
* Γ is well formed in E, and Γ ⊢ x ≡ y : T.

[StrengthGate](StrengthGate.v) lets a caller choose an arbitrary reduct z.
The constructed expression takes one raw head step to z on every input.
Typing it at A is equivalent to the preceding conditions and z : A at
the compiled bound. This gives a systematic way to generate test pairs
that agree after reduction and differ at formation.

Sharing matters even before running a checker. [StratChainSavings](StratChainSavings.v)
proves a family for n ≥ 1 where the generated context contains n local
variables with packed instances and `2^(n+1) − 2` with the original
construction. For 20 declarations the counts are 20 and 2,097,150.
This measures the output telescope only.

## A verified separation in inference fuel

[EquationsTower](EquationsTower.v) builds a type expression Pₕ using
Church numerals and iterated powers of two. Consider the closed term
`λ f : (Pₕ → Pₕ), λ x : Pₕ, f x`. Define `tower(0) = 1` and
`tower(h+1) = 2^tower(h)`. For h ≥ 10 the following results hold.

* [Ordinary inference](EquationsClosed.v) on the rendered LeanPort
  source has first success at precisely `Threshold.beta h + 3`,
  at least `tower(h) + 3`. [EquationsDefault](EquationsDefault.v)
  covers the runtime variant, proves the source size `51 + 108h` and
  shows the default depth 50,000 is insufficient.
* At h = 10, a 1,131-node **closed** source, the unmodified
  [cached checker](EquationsCached.v) starts from empty tables, declines
  at each uniform fuel below 6 and returns the expected type at 6.
* For the **open** call `f x` at every h ≥ 10, after context preparation,
  the [shared checker](EquationsSharing.v) succeeds at uniform fuel 2.
  [EquationsSharingState](EquationsSharingState.v) certifies the entry
  state. The new `FastInference.attempt` at 2 also synthesizes the closed
  translated `VExpr` family ([fast_closed](EquationsClosed.v)).

Fuel counts recursion allowances. These theorems give no ratio of CPU
time, memory consumption or x64 instruction counts.

## Which extensions and which checker calls?

[PureMoreTransport](PureMoreTransport.v) proves that equality of the
ordinary typed theories of two well-formed environments preserves the
depth-sensitive record. Recover the depth witnesses in the destination
using the structural theorem. An added list of equations is conservative
with well-formed output exactly when each equation is already derivable.

[PureMoreSchedule](PureMoreSchedule.v) allows a block to be reordered
into ordinary declarations and redundant equations. [PureMoreGraph](PureMoreGraph.v)
and [PureMoreAliases](PureMoreAliases.v) handle finite cyclic aliases of
fresh names of one signature by replacing each connected component with
a star of definitions. This concerns declarative equality and gives no
termination guarantee for following the original directed edges.
[PureMoreReplay](PureMoreReplay.v) proves existence of a pure presentation
in Prop. [Execution](PureMoreDecision.v) needs the actual list as data.

[CheckerRelease](CheckerRelease.v) supplies the empty-environment premise
for LeanPort's checker theorems. The unified cached and persistent results
require acceptance from the initial state and the upstream `unified_request`
predicate. This covers DAG, ordinary and mutual requests and inductive
batches carrying the unsafe flag. It excludes quotients and safe inductive
batches. The flag is the upstream predicate's own condition. The results
do not certify unrestricted declaration admission or equivalence of engines.

Under a `SetTheory` instance, [SepCheckModel](SepCheckModel.v) transfers
successful empty-global checks in translated contexts to con-leche
denotation for satisfying valuations. [SepConsistency](SepConsistency.v)
proves relative consistency with that model hypothesis.

There are also model-independent results in the empty environment.
[SepTruthIdentity](SepTruthIdentity.v) shows every closed term of
`Π A : Sort u, A → A` is definitionally the identity.
[SepTruthSelector](SepTruthSelector.v) excludes checker acceptance at
`Π A : Sort u, A` whenever u has a positive valuation.
[SepTruthHead](SepTruthHead.v) shows that a putative closed proof of
bottom applied to a fresh proposition must diverge under the stated
head evaluator. Finite normalization up to proof irrelevance allows a
proof leaf, so it does not settle this remaining consistency question.
