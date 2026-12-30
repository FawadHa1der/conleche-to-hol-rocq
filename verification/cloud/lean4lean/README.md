# What can one Lean kernel prove about another?
> **Closed tests and a fresh variable.** [Illustrated article](https://fawadha1der.github.io/conleche-to-hol-rocq/discoveries/)
> · [Cancellation proofs and replay](indexed/cancel/README.md).
> Dependent product cancellation now holds in the reachable singleton.
> The remaining injectivity field is equivalent to removing one unused
> assumption from a comparison at one fresh argument.
> [A local repair](indexed/cancel/Repair.v) recovers a well-typed
> dependent section from the submitted program’s constructor answers.
> [Two accepted histories](indexed/cancel/Public.v) now have the
> same rebuilt environment but different validity.
> [The exact limit](indexed/cancel/Carrier.v) explains why this
> construction still leaves the general question open.

> **Reachable histories.** [When the checker rebuilds a variable](indexed/reach/README.md)
> gives a two-call counterexample from empty and explains the remaining
> injectivity condition for certified histories.

> **Follow-up.** [Dependent observers and Lean4Lean injectivity](dependent/README.md)
> proves all four structural fields for empty and pure environments,
> recovers open dependent judgments, and gives counterexamples for
> unrestricted histories. The open questions in the earlier account below
> motivated that work. The empty-domain limitation of the set model remains.

**Two results connect the actual Rocq developments.** One is computational. A fixed
term with two lambdas turns LeanPort's public inference function into an exact test
of con-leche universe semantics. The other is a proof transfer. For a fragment of
types, a con-leche derivation about a transformed term yields a LeanPort typed
equality about the original terms.

[Recursive replay and evidence](../evidence/lean4lean-depth-v1/README.md) ·
[Exact sources and 149 queries](depth-pins.json) ·
[First bridge](../evidence/lean4lean-universes-v1/README.md) ·
[Interactive examples](explore.html) (download the HTML file and open it locally)

All statements here concern the pinned **Rocq ports** unless identified as source
observations or proposals. LeanPort means the [Lean4Lean port at 5aaf5789][lean].
ConLeche means [this repository's port at d4cb0b1e][con]. The proofs use three
separate Rocq namespaces. Production rules, caches, source imports and binaries
are unchanged. This is a separate experiment from the paused end-to-end port.

| Question | Checked result | Start reading |
|---|---|---|
| Does con-leche's successful sort conversion compose transitively? | A three-term counterexample survives the cache and the relational kernel. | [Judgments](Judgments.v) |
| What exactly goes wrong? | Two valuations need opposite arms of a maximum. One local change makes every definite answer exact and retains all prior successes. | [Opposite](Opposite.v), [Repair](Repair.v) |
| How many values are enough to decide equality for arbitrary open levels? | Three, with at most one parameter above 1. All complete finite test sets are characterized. | [LevelDecision](LevelDecision.v), [Optimal](Optimal.v) |
| Does a failed comparison give useful information? | A concrete countervaluation, and for the dual-rail encoding, a satisfying Boolean assignment. | [EveryName](EveryName.v), [DecodeCNF](DecodeCNF.v) |
| Can we avoid an exponential list? | Direct evaluation gives the same verdict. A checked example needs eight candidate assignments where the list has over three billion entries. | [BinaryGrowth](BinaryGrowth.v), [SparseSearch](SparseSearch.v) |
| Can the set model recover function types? | There are exactly two exceptional product values. A double predicate construction recovers the domain and all live fibres. | [ProductBoundary](ProductBoundary.v), [Continuation](Continuation.v) |
| Can we transfer a kernel judgment? | Yes for closed nondependent trees with sorts, bottom and arrows, under explicit model and formation hypotheses. | [TaggedKernel](TaggedKernel.v) |

## 1. A missing transitive edge

Universe expressions evaluate to natural numbers. The interesting operation is
`imax(x,y)`. When `y=0` it yields zero, otherwise it yields `max(x,y)`.
For one parameter `p`, form

```text
a = p + 1
b = 1 + imax(p,p)
c = max(1, imax(p + 1,p))
```

At zero all three evaluate to 1. At every positive p they evaluate to p+1.
Yet the [original comparator](../../../rocq/LevelCompare.v#L95-L117) at its
default fuel gives the following results.

| Inputs | `isEquiv` | Cached calls in sequence | Relational `DefEq` on sorts |
|---|---|---|---|
| a, b | Some true | Some true | derivable |
| b, c | Some true | Some true | derivable |
| a, c | Some false | Some false | impossible |

[Triangle](Triangle.v) computes the calls and proves that no equality of canonical
keys can coincide with this success relation. [RelationalProbe](RelationalProbe.v)
inverts the mutually defined [kernel rules](../../../rocq/Kernel.v#L26-L185).
Sort-to-sort derivability is precisely an accepted comparison in either direction.
In particular, reduction, symmetry and proof irrelevance cannot recover the missing
edge. This concerns the relation called `DefEq` in that file. Its constructors
include symmetry and reduction on the left. There is no general transitivity rule.

[Judgments](Judgments.v) proves the three calls in sequence starting from **any**
valid cache. Inserting the third pair with value true violates
[`EqValid`](../../../rocq/CachedLevels.v#L11-L29) for every previous table.
The current cache passes this example. A transitive optimization would change
the observable behavior. Keep semantic facts and exact operational memo entries
separate. A negative entry records a comparison outcome and may relate equal values.

The same file proves an exact characterization using ConLeche's own
[`DefEqSem`](../../../rocq/Semantics.v#L823-L831) on sorts in the empty term
context, for any given environment model. Requiring equality at every universe
valuation is equivalent to a positive LeanPort decision. A negative LeanPort
decision produces a valuation falsifying that semantic judgment. Thus the missing
edge witnesses incompleteness. It gives no example of unsound acceptance.

### The difference is observable under a binder

Consider `(fun X : Sort c => X) (Sort p)`. Its argument has type `Sort a`.
[TypedProbe](TypedProbe.v) proves a LeanPort typed β equality and separately
computes `Checker.infer` and `Checker.check` at fuel 9. Both succeed.
[KnotProbe](KnotProbe.v) proves con-leche's full `pureKnot` inference in the
empty environment returns `Invalid ParameterMismatch` for every mode and
every outer fuel of at least four. Its unchecked `inferIO` and weak-head
reduction succeed. Using a as the annotation passes on both sides. Using
zero fails on both. The relational non-derivability holds for **every**
environment, context and proposed result type.

## 2. Why one branch is enough to repair definite answers

After stripping a successor, con-leche tests an inequality of the form
`p ≤ max(A,B) + d`, with a signed offset d. It tries to choose one arm that
works for every environment. At the missing edge, d is −1. The constant arm
works at zero, and the guarded arm works for positive p. Neither works globally.

[Axis](Axis.v) proves something stronger. For **any** right side t, the universal
inequality `p ≤ t + d` holds exactly when it holds at these two assignments.

1. Set all parameters to zero.
2. Set only p to N where N exceeds `successor_depth(t) + d`. The executable
   test takes `N = 1 + successor_depth(t) + max(d,0)`.

The first assignment is the minimum when p vanishes. If the second passes,
the value on that axis exceeds the offset achievable without p. A contributing
path must carry p. For positive p, its active guards stay active as other
parameters increase from zero. The proof tracks the affine lower bound through
every constructor, including nested imax. [Opposite](Opposite.v) characterizes
failure of a uniform arm **iff** each arm wins exactly one of the two tests.
This requires d < 0 and failure of a structural guard condition.
[AxisSplit](AxisSplit.v) proves that the original zero/successor split on p
establishes the condition after substitution and simplification.

The experimental [Repair](Repair.v) replaces only the **parameter versus max**
dispatch with the two evaluations. It reuses the original general dispatcher,
shortcuts, order of arguments, signed offsets and imax rules everywhere else.

* `patched_exact` and `patched_equiv_exact` prove that every definite answer,
  true or false, agrees with the universal semantics, at any comparison fuel.
* `patched_preserves` and `patched_equiv_preserves` retain every original
  success at the same comparison fuel. The additional tree traversals cost work.
* [Transfer.strict_repair](Transfer.v#L24-L27) computes the missing positive.
  `None` is still possible. Exhaustion is a separate outcome.
* `Transfer.bounded_exact` runs the experiment first, then uses sparse direct
  evaluation on exhaustion. The resulting total Boolean agrees with LeanPort
  on every translated pair. Neither path of this version constructs normalized
  atom lists. The alternative `combined` uses LeanPort itself for fallback.

The name `bounded` refers to the first stage's fuel. The fallback can still
take exponential time. This experiment changes negative outcomes and potentially
resource behavior, so installing it in the source-faithful port would require a
new specification, cache contract and downstream verification.

## 3. An optimal finite test for an infinite semantics

[EveryName](EveryName.v) maps every hierarchical ConLeche name into LeanPort's
name type. It preserves empty components, nested strings, numbers and lists
of unrestricted naturals. Decoding after encoding is the identity. This lifts
every valuation and prevents aliasing. It is a semantic encoding, with no wire
format or arena identity claim.

LeanPort follows the guarded normal forms attributed to Yoan Géran in its
[notice](LeanPort-NOTICE). Our proofs concern its actual list-backed
[normalizer][normalizer]. A normalized term is a max of guarded constants and
guarded expressions `x+k`. Guards require a set of names to be positive.
[GuardInvariant](GuardInvariant.v) proves that generated variable atoms guard
their own variable, constants have positive height, and every offset is bounded
by the longest path of successors in the source tree.

Suppose a left atom has no dominating atom on the right. Set its guard names to
1 and every other name to 0. For a variable atom, additionally raise its own
name to D+2, with D the larger successor depth of the two inputs.
Any right atom requiring a new name is disabled. A different variable contributes
at most D+1. An atom on the same variable with a large enough offset would
have dominated the left atom already. The constant case uses the least positive
valuation. The **same** assignment beats the **whole** right list. See
[`atom_separates`](AtomComplete.v) and [`negative_witness`](LevelDecision.v#L48-L76).

This proves constructive completeness of the original meta-free comparisons
at a sufficient fuel of the larger input node count. A returned `Accept false`
already suffices to extract the counterexample, even below that budget.
For one-way order only the right depth is needed.

### Sharpness and the exact classification

The [sharp family](Sharp.v) has three parameters and successor depth D.

```text
masked  = max(y + D, imax(x,z))
exposed = max(masked, imax(x,y))
```

They differ **exactly** when `z=0`, `y>0` and `x>D+y`. This one pair rules out
every two-value alphabet. With maximum value at most D+2, its only separating
triple is `(D+2,1,0)`. Both ports' evaluators satisfy the characterization.

[Optimal.alphabet_classification](Optimal.v) goes further. A finite set A tests
**all** meta-free LeanPort equalities of depth at most D exactly iff

* A contains 0,
* A contains two positive values L and H with `H > D + L`, and
* when D ≥ 2, A contains 1.

The extra condition first appears at depth two because `imax(2,y)` and y
differ only at y=1. At depths zero and one a shift of the positive inputs
and a monotone map back suffice. Thus the optimal bounded set is forced,
and the largest required value grows with depth.

[lean]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq
[con]: https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/d4cb0b1e6bf5b0cfb03ba81e08d52dfee71e67f4/rocq
[normalizer]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/Universes.v#L30-L108

## 4. A two-lambda SAT test and a way around a memory cliff

Keep the term skeleton fixed and vary only two universe annotations.

```text
fun x : Sort v => (fun y : Sort u => y) x
```

* [BinderProbe](BinderProbe.v) constructs the declared parameters without
  duplicates. LeanPort's public `Checker.infer` returns the expected function
  type exactly when u and v have equal values at every valuation. The proof
  handles its syntactic shortcuts, shifts, weak-head checks and explicit fuel.
* [KernelBinder](KernelBinder.v) inverts the con-leche relational judgment.
  [KnotBinder](KnotBinder.v) proves exact agreement of the executable and
  relational acceptance of this family, for every mode and environment,
  with at least five outer calls. `Some false` yields `Invalid ParameterMismatch`.
  `None` yields `Exhausted UniverseMismatch`. [Transfer](Transfer.v) proves that
  con-leche acceptance implies LeanPort acceptance. The converse fails on a,c.

Now use the [existing dual-rail reduction][sat] for a CNF formula F.
Each variable has a positive and a negative rail. Set u to `small n` and v
to `big F` through the bridge. At the constructed budget the result is exact.

| Public LeanPort inference | Boolean meaning | Checked consequence |
|---|---|---|
| Accept the expected type | F is unsatisfiable | `BinderProbe.cnf_acceptance` |
| Reject TypeMismatch | F is satisfiable | `Transfer.mismatch_solution` constructs a model of F |

[DecodeCNF](DecodeCNF.v) characterizes **every** separator. The small expression
evaluates to at most 1 and some active rail hits each clause. This precludes
both polarities of one variable being active together. All completions on unused
variables satisfy F. Conversely, a canonical dual-rail valuation separates iff
its Boolean assignment satisfies F, and decoding recovers that assignment
pointwise. The formula `x` forces true, and `x ∧ ¬x` gives a positive comparison.

For n variables and c equal to the number of clauses plus literal occurrences,
the two annotations have **20n + 2c + 6** level nodes combined. Inference gets
**10n + 2c + 7** fuel. This transfers the unsatisfiability reduction to a fixed
term shape. The metric counts a parameter as one node. A bit-cost model, a
formal complexity-class proof and a bound on total recursive calls would
require separate work.

### Why linear fuel can still exhaust memory

For m copies of the single tautology `x ∨ ¬x`, each imax over a binary clause
branches into two copies of the previous gated expression. The rail atoms
add two more entries. The recurrence for the gate is `g(0)=1`,
`g(m+1)=2g(m)+2`. The larger annotation adds four entries.
[BinaryGrowth.binary_growth](BinaryGrowth.v#L92-L104) proves the exact output
list length with multiplicity. The next table evaluates that theorem.

| Copies m | Inference fuel | Atoms in the larger normalized list | Direct search leaves |
|---:|---:|---:|---:|
| 1 | 23 | 8 | 8 |
| 10 | 77 | 3,074 | 8 |
| 20 | 137 | 3,145,730 | 8 |
| 30 | 197 | 3,221,225,474 | 8 |

[SparseSearch](SparseSearch.v) traverses the original expressions at assignments
on their k distinct names. Each name may be 0 or 1, and at most one may take
the high value. The full tree has `2^k + k·2^(k−1)` leaves for k ≥ 1 and one
for k = 0. Short-circuiting may visit fewer. `sparse_eq_exact` proves agreement
with LeanPort for **all** translated levels. `thirty_clauses` evaluates the direct
procedure in Rocq and checks its answer and the eight-leaf count. Only the
formula for the large list was evaluated. No three-billion-element list was built.

This suggests a concrete policy for a separate semantic oracle. Try the local
repair first, then direct search for low parameter counts. For many independent
names, compare estimated costs or use the original normalizer. The current
proof covers both fixed fallback choices. Runtime heuristics are future work.
This example diagnoses a mathematical source of growth in LeanPort's algorithm.
It does **not** diagnose the separate con-agua audit that was stopped on request.

## 5. What the model forgets, and how to preserve it

Write Π(A,B) for the semantic product `piV A B`. The exact rule proved in
[ProductBoundary.product_kernel](ProductBoundary.v#L58-L86) is

```text
Π(A,B) = Π(A′,B′) iff at least one of these holds
    A = A′ and B(x) = B′(x) for every x ∈ A
    both products are empty
    both products are the singleton truth value
```

Outside the two exceptional values, take a section distinct from the proof
point. Its graph determines the domain. Patch it at one input with any element
of one fibre. Equality makes the patched graph a section of the other family,
which gives inclusion at that input. Repeat in reverse. The proof uses the
classical laws of the parameterized set interface and needs no global choice of
sections. Sorts themselves are recoverable because the universe tower is strictly
increasing and membership is irreflexive.

The exceptional cases matter even for inhabited function types. Put
`⊥ = ∀ P : Prop, P`, `Fₙ = Sort n → ⊥`, `T₀,ₙ = Fₙ → ⊥` and
`Tₖ₊₁,ₙ = Tₖ,ₙ → Prop`. The F family denotes the empty set. At any fixed
positive k the T family has one common inhabited, non-propositional value
independent of n. Each outer layer has an explicit inhabitant. Yet different n
cannot have a common pure parallel-β reduct. [Propagation](Propagation.v)
proves this and states the stronger typed separation **conditionally** on
sort and product inversion. An unconditional full typed inversion theorem
would be a substantially different result.

### A double predicate observer

[ProductProbe](ProductProbe.v) first shows the set-theoretic idea using
`{∅, B(x)}`. More usefully, the following construction uses only the common
type language. Define

```text
P(X) = X → Prop
O(A,B) = ∀ x : A, P(P(B(x)))
```

P is injective on semantic inputs. It is always inhabited and becomes the
singleton truth value exactly on the empty input. The second P ensures that
each fibre has a uniform inhabitant and lies outside the propositional universe.
Thus `O(A,B) = O(A′,B′)` holds exactly for equal domains and equal fibres on
the domain, **including** the original exceptional cases. No function of
the already collapsed product alone can recover this observation.
[Continuation.double_is_first](Continuation.v#L190-L199) demonstrates the
minimality among zero, one and two predicate wrappings on the same pair.

[Continuation](Continuation.v) proves LeanPort typing, interpretation for the
restricted syntax and an upper universe of `max(u,v,1)` under the given
membership assumptions. [ConObserve](ConObserve.v) proves the exact law for
the actual con-leche interpreter on arbitrary expressions, equivalence of
well-denotation for the product and observer, and compatibility with lifting,
term substitution and level substitution. Observation records extra information
while the domain and family are available. Definitional equality between a type
and its observation would require a separate argument.

### A kernel judgment crosses the boundary

[TreeReflection](TreeReflection.v) first handles a known common tree shape.
[TaggedTree](TaggedTree.v) removes that hypothesis. Its grammar is

```text
t ::= ⊥ | Sort u | t → t
```

There are no free term variables. Universe parameters are permitted.
The single dependent expression ⊥ is a fixed leaf. Use the inhabited singleton
`P(⊥)` as the domain tag for a leaf. Encode a leaf X by `O(P(⊥), λ_. X)`.
Encode an arrow recursively by O on its encoded children, with constant
codomain. Every encoded subtree is inhabited and differs from the singleton.
Hence a leaf cannot be mistaken for an arrow. Inhabitance lets us read each
constant codomain, even when the **original** domain was empty.

[TaggedKernel.kernel_to_lean](TaggedKernel.v#L114-L125) composes actual
`Kernel.Infer`, `infer_sound`, `defeq_sound`, the con-leche interpreter, the
numbered valuation bridge and tree reflection. Given well-formed t and s, a
ConLeche `SetTheory` instance and a model of environment E, it takes

```text
ConLeche.DefEq E [] (kernelObs t) (kernelObs s)
```

and yields

```text
LeanPort.VIsDefEq L U G (treeExpr t) (treeExpr s) (VSort (treeLevel t))
```

for any LeanPort environment L and context G. The conclusion concerns the
**original** trees. [The empty specialization](TaggedKernel.v#L134-L152)
constructs its environment model locally, retaining the set-theory hypothesis.
There is no `DefEqInjectivity` premise in this transfer. There is also no
derivation of the general injectivity property needed by LeanPort's
[cached stream soundness theorem][stream]. Variable-dependent codomains,
open term contexts, full proof irrelevance and arbitrary definitional equality
remain outside the reflection result.

## 6. Consequences for the larger projects

**Con-agua.** The actual zero gate is particularly well behaved.
[EveryName.con_zero](EveryName.v) proves coincidence of positive decisions
against zero for every ConLeche level. [Judgments.zero_reply](Judgments.v#L50-L60)
transports the *unfolded* singleton-word contract with the actual 64-bit W
constructor. The [original contract](../../../rocq/AguaLLevelEquivZeroContract.v#L8)
and [physical trace theorem](../../../rocq/AguaLPendingGuardOrigin.v#L106-L115)
were inspected separately. Their modules are outside the 67-library run.
A next composition can retain the arena invariant, physical read, pinned
zero, valid entries and successful trace, then apply `con_zero`. No new
reachability, memory safety, ABI or actual x64 execution result follows here.

**HOL Light.** Source comparison identifies specific obligations. The
[con-leche dispatcher](../../../hol-light/level_compare.ml#L52-L81) represents
d as positive minus negative counters. Its parameter/max branch uses the
same OR. [The residue invariant](../../../hol-light/source_cached_invariant.ml#L29-L33)
requires exact cached Booleans. The [LeanPort HOL normalizer][holnorm] has
guarded constants, self-guarded variable atoms and the extra membership check.
[Its conversion code][holconv] uses that test on sorts and comparison to zero.
A useful first HOL theorem would be the two-probe order characterization with
`eval(left) + neg ≤ eval(right) + pos`, followed by the deterministic triangle
and the separately named repair. These are source observations and a proposed
proof order. No HOL process or upstream binary was run here.

**Foundations.** The upstream [Carneiro bridge][carneiro] separately connects
a sequence of inaccessible cardinals to the Lean set-theory interface.
The Rocq [CoreBridge](../../../rocq/CoreBridge.v) constructs a set interface
from primitive operations, meta-logic and laws. These results concern model
availability. Reflection asks what equal interpretations let one recover.
The collapse theorem shows why supplying a stronger model-existence hypothesis
alone does not recover a lost product domain. No cross-prover transfer of
large-cardinal hypotheses is assumed.

## 7. What to carry across a proof boundary

The two failures have a common structure. One loses the **choice of an arm
as a function of the valuation**. The other loses the **domain and family
that produced an empty or trivial product**. In both cases later reasoning
with just the collapsed result has a provable limit. For the comparator,
canonical keys cannot reproduce the triangle. For products,
`no_observation_decoder` rules out recovering O from Π alone.

The useful information differs at each boundary. A zero test needs only the
all-ones valuation. A parameter-versus-maximum test needs two probes.
Arbitrary equality needs a finite support and one possible high parameter.
An arrow tree needs recursive observations that distinguish its constructors
and preserve inhabited domains. This gives a practical design for shared
certificates. Record the weakest information that the next theorem can
consume, with separate evidence for operational behavior.

The most important open test for the model construction is a genuinely
dependent codomain in a variable context. If A is empty, any observation
that inspects B only at elements of A has no data about B. The tagged-tree
proof avoids this by changing the domain recursively and using constant
codomains. A dependent extension would have to explain how a variable of
the transformed domain supplies the original variable used by B, or give a
different relation on open terms. Testing this first would expose the central
obligation before investing in a port of the full typing calculus.

## Reading and reuse

The most compact entry points are [Transfer.v](Transfer.v) for algorithms
and [TaggedKernel.v](TaggedKernel.v) for derivations. For the commands,
recorded assumptions, diagnostic failures and independent review see the
[evidence guide](../evidence/lean4lean-depth-v1/README.md).
The [interactive page](explore.html) illustrates the formulas locally. Run
`node verification/cloud/lean4lean/test_explore.cjs` to check its arithmetic
and control handlers on all 8,272 bounded triples offered by the page.
The [earlier bridge](UniverseBridge.v) and its original [driver](check.py)
are unchanged. The adapted proof in DecodeCNF credits the pinned LevelSat source.
See the upstream [license](LeanPort-LICENSE) and [notice](LeanPort-NOTICE).
These results establish claims for the stated implementations. No priority
claim is made about the underlying mathematics.

[sat]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/LevelSat.v#L431-L575
[stream]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/VerifyCachedChecker.v#L6412-L6418
[holnorm]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/hol/kernel_v3_complete/hol/universe_decision555.ml#L34-L102
[holconv]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/hol/kernel_v3_complete/hol/conversion_fallback596.ml#L47-L102
[carneiro]: https://github.com/leanprover/con-leche/blob/e3fd221f1e43826653e210ff725fb2cc3e0d93f0/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L169-L204
