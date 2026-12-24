# What an index can recover

See the [current continuation](ADVANCE.md) and [verification steps](REPLAY.md).
The latest results connect [ordinary arrow programs to public checking](ATOM.md),
recover [mixed dependent patterns](DLEAF.md), determine the
[dependent checker costs](DEXEC.md), solve [trial admission games](GROUP.md)
and strengthen [the collapse lower bound](MARKER.md).

---


Start with [the current proof frontier](ADVANCE.md) and the
[replay guide](REPLAY.md). For arbitrary labelled programs see
[the public evaluator](MACHINE.md). For computed tree motives see
[exact checking and admission](SHAPE.md), the [inference spectrum](SHAPE-ALPHA.md),
[opaque history counterexamples](SHAPE-HISTORY.md) and
[optimal trial admission strategies](SHAPE-AUDIT.md). For the
collapse decision see [the exact edit cost](SPLIT.md). The earlier
research notes below describe their original checkpoints.

---

Start with [the current results and next proof](ADVANCE.md) and
the [replay guide](REPLAY.md). [Dependent motives](MOTIVE-CHECK.md)
separate raw conversion from checked equality. [Opaque declarations](MOTIVE-HISTORY.md)
show why the original scanned history matters. [Tree-shaped motives](MOTIVE-TREES.md)
are an experimental extension.

For universes, see [exact identification](IDENTIFY.md) and
[public sort comparison](COMPARISON.md). For a declarative recursor,
see [the full support table](SUPPORT.md), [sharp penalty costs](PENALTY.md)
and the [leading cost with hidden input](WINDOW.md).

---

[Computed gates](GATES.md) handle runtime guards at every node.
In the [nested Church family](GATE-CHECK.md), only one of 2^N
programs with identical public evaluation is typable. The theorem
checker exposes N + 1 different fuel responses. A separate
[neutral header](NEUTRAL-DOMAIN.md) can reject before a costly
universe test.

For the [selector problem](SHARED.md), start with the new
[exact exponential bounds](SPARSE-OPTIMUM.md). They use one fixed
public input with unrestricted depth-one outputs. For regular
outputs see [both levels hidden](BOTH-TOTAL.md), [regularity and
collapse together](JOINT-TOTAL.md), [multiple rows](BLIND-ROW.md)
and [recognition without a depth bound](UNARY.md).

See the [current proof targets](ADVANCE.md) and [replay guide](REPLAY.md).
The earlier checkpoints below preserve the questions as they arose.

---

**Computed choices.** [Program guards](DECISION.md) give exact
executable and active results, including failures to dispatch.
[Typing](DECISION-TYPING.md) rules out a miss and exposes the
fixed-index restriction. [Independent programs for the index and
major](SYNC.md) allow both typed choices. Identical public results at
every fuel can hide a wrong index.

**Universe levels and admission.** [Zero-face growth](ZERO-FACE.md)
and [semantic imax elimination](AXIS-PREFIX.md) simplify the
selector spectrum. [Hidden levels](HIDDEN.md) gives the optimal
adaptive recognition cost at all depths for two or more parameters.
See also the [height tradeoff for triples](HEIGHT.md) and
[admission of dependent domain trees](DOMAIN.md).

Start with [next proofs](ADVANCE.md) and the [replay guide](REPLAY.md).
Earlier checkpoints follow.

---

**New checkpoint.** [Rank one](ORIGIN.md) forces a single-rule
collapse when no row crosses at the origin. [Adaptive rank queries](ADAPTIVE.md)
need five evaluations at three parameters and successor depth zero.
[Active completion](COMPLETION.md) identifies the work left by a
mixed public call. [Arrow programs inside choices](SWITCH.md)
have an exact halting correspondence and a separate criterion for
typing every leaf. [Admission](RESUME.md) resumes comparison under
exposed binders. See [next proofs](ADVANCE.md) and [replay](REPLAY.md).

---

**Current results.** [Wrapped programs](WRAPPED.md) now have an
exact reduction path starting from the wrapped reading. [Mixed
histories](MIXED.md) handle reached calls to both generated recursors.
[Lazy unfolding](LAZY.md) gives a family where hints alone make the
admission fuel gap unbounded. [Universe sampling](RAYS.md) gives a
table for every cut of a shared block and the exact minimum number of
fixed evaluations for level equivalence at every depth. See the
[continuation guide](ADVANCE.md) and [verification instructions](REPLAY.md).

**Nested checkpoint.** [Public reduction with nested recursors](NESTED.md),
[cancellation without index comparisons](FAMILY.md),
[beta admission under binders](POSITIVE.md) and
[dependent product cancellation](PRODUCT.md) are covered in the
[continuation guide](ADVANCE.md) and [verification instructions](REPLAY.md).
The earlier checkpoints follow.

**Previous results.** [One fixed typing observation](PROBE.md) detects the
full shared profile with one binary or two unary additions. See the
[exact sort and product tests](CUTVIEW.md) and [guard search](GUARDS.md).
[Arrow computations](IOTARUN.md) now run under generated singleton
recursors. [Branch soundness](TYPEDIOTA.md) reduces to family cancellation,
with a proof for [open terms in restricted histories](OPENIOTA.md).
[Automatic batch preparation](AUTO.md) entails public acceptance for a
fragment with [computed types](CONVERT.md). Start with the
[continuation](ADVANCE.md) and [replay instructions](REPLAY.md).

**Earlier results** — With a shared selector level and motive,
[H + 2 recursors suffice and can all be essential](SHARED.md),
where H is the maximum successor depth of the output levels.
[One recursor at rank two encodes Boolean satisfiability](CNF.md).
[Execution and admission](CORRESPONDENCE.md) now cover readable
lambda paths beyond the compiler image, projection programs,
composite declaration bodies and terminating bare-constant unfolding.
[An exact zero test](ZERO.md) avoids exponential intermediate output
on a concrete family while preserving every admission response.
The collapse constructions are declarative. The admitted streams
preserve injectivity.

**Independent extra parameters** — [Independent universe parameters](INDEPENDENT.md)
give an exact criterion for total collapse. [Executable checks](EXECUTION.md)
now cover open calls at all checked levels, arbitrary applications of
identities and mixed admission histories in a restricted fragment.

**Shared-universe results** — [Two recursors can jointly reach every numerical
rank](COMPOSITION.md) while no finite list in this family reaches
total collapse. [Public weak-head reduction](MACHINE.md) agrees with
erased lambda programs even with open, independently annotated binders.
The executable rejects the proposed two-recursor histories.

A proposition with a single constructor can store a proposition `P`
as data. If the constructor has type `Π P : Prop, B P`, the index of
the result already tells us which field was supplied. An eliminator
can return that field without examining a proof. Hiding the index
changes the answer, even though there is still only one constructor.

These results use the executable and declarative judgments of
[pinned LeanPort](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
For the exact shared-universe spectrum and executable gate for two
constructors, see [the indexed limit](LIMIT.md). Other results include [the admission correspondence](IotaBridge.v),
[the two rejected proposals](Contrasts.v), [the open program theorem](LabelledProgram.v)
and [the strict order on constant-free judgments](LimitOrder.v).
See [replay](REPLAY.md) for kernel evidence and [continuation](ADVANCE.md)
for the remaining work.

## The gate is sufficient on these inputs and stricter than injectivity

Use the three [concrete inputs](../next/Singleton.v) with the original
names, parameter lists and generated rule bodies. A small recursor
eliminates into Prop. A large one has a fresh motive universe.

| Case | Result of `C P` | Generated | If small | If large |
|---|---|---|---|---|
| Direct | `B P` | large | injective | injective |
| Wrapped | `B ((λ X : Prop, X) P)` | small | injective | injective |
| Hidden | `B` | small | injective | fails product cancellation |

Here **injective** means all four fields of LeanPort's
`DefEqInjectivity`. Each row concerns a separate declaration update.
The two right columns include counterfactual declarative proposals.
**The executable rejects both enlarged Wrapped and enlarged Hidden.**
Only Hidden with a potentially positive motive is unsafe in this table.
[SingletonCases.v](SingletonCases.v) handles any well-scoped target,
using evaluation at all ones to test whether it is identically zero.

[Prefix.transport](Prefix.v) quantifies over all prior executable
environments, fuels and submitted recursor lists. Success is equivalent
to availability of the three names and success on the empty environment
returning the generated block. The new list is exactly that block
followed by the old environment. With either canonical proposal a
duplicate name takes precedence over fuel exhaustion. For fresh names
fuel below two declines, and from two on only the generated size succeeds.

[SingletonBridge.bridge](SingletonBridge.v) starts from a declarative
history with injectivity. Its cross-environment hypothesis is agreement
on absent names. It projects the three **returned** declarations,
extends the history with one `VDInduct`, preserves old lookups and
identifies the exact new equation. The new signatures match the reader.
Full signature agreement is also preserved when it holds initially.
[IndexedProject.v](IndexedProject.v) and [HiddenProject.v](HiddenProject.v)
check the metadata and binder shapes, read the signatures and branch,
and reconstruct the application and result type. They cover these
blocks and a restricted expression fragment. A projection alone is
insufficient evidence of successful admission.

### Why large elimination works here

At a well-scoped universe `u`, write the indexed rule as

    F M minor (index P) (C P)  ≡  minor P

For Direct, `index P = P`. For Wrapped, one beta step gives that
equality. Under `i : Prop, t : B i`, proof irrelevance compares `t`
with `C i` after index conversion. This lets us type

    F ≡ λ M minor i t, minor i

[IndexedDelta.iota_iff_delta](IndexedDelta.v) proves both directions
inside any closed environment with the three required signatures.
It opens the lambda-bound rule at fresh variables, compares the
constructor with an arbitrary proof and uses eta at dependent products.
[IndexedExtension.extension](IndexedExtension.v) proves equality of
**all** typed judgments with the ordinary extension by two constants
and one definition. [RuleReplacement.v](RuleReplacement.v) transports
injectivity, including the depth-sensitive field. [BlockWeakening.v](BlockWeakening.v)
separately proves that freshness is necessary and sufficient to reuse
a previously well-formed declarative inductive block in a larger
ordered environment.

### What the machine actually compares

[IotaBridge.admitted_open](IotaBridge.v) joins admission, declaration
history, the executable's open branch context, both terms and the
inferred result type in one theorem. For every successful proposal,
even above an arbitrary matching prefix, both sides infer that type
at fuel two or higher, the call reduces to the branch at four or
higher, and checked equality succeeds at five or higher. The result
is a `VIsDefEq` judgment in the translated well-formed context.
[ExecutableIota.v](ExecutableIota.v) sharpens these bounds on the
empty prefix and proves symbolic core reduction with extra arguments.

A negative control fixes Direct's motive to return Prop and its minor
to return the field. Put `⊥ = Π X : Prop, X` and `⊤ = ⊥ → ⊥`.
Pass `⊤` as the index and `C ⊥` as the major. The reducer reads the
field and returns `⊥` from fuel four. Raw `defeq` says true from five.
Inference and `check_defeq` both reject with `TypeMismatch` from six.
Below each threshold that operation declines. [IndexMismatch.mismatch](IndexMismatch.v)
also proves that the translated call has **no declarative type**.
More generally, for closed constant-free propositions P and Q typed
in the empty theory, this particular call with index Q and major
`C P` is typable exactly when P and Q are definitionally equal there.
The converse direction uses a separating interpretation `B P := P → P`
and interprets C by the identity at each P.

## A level below S(1)

The polymorphic Church-selector test S(v) compares two projections
that take an arbitrary `X : Sort v` and two inhabitants of X.
The [new fixed-domain test](PropSelectors.v) compares just

    (λ P Q : Prop, P) ≡ (λ P Q : Prop, Q) : Prop → Prop → Prop

It is equivalent to equality of any two propositions at Prop in any
well-formed context. S(1) implies it. **The converse fails even in a
single well-formed declarative inductive history.** The large Hidden
proposal is the counterexample. The [recovery argument](HiddenCollapse.v)
applies the recursor with a minor that returns the hidden proposition,
using an extra argument to reach the required universe. The majors
are proofs of the same B. Their equality therefore equates arbitrary
propositions. [HiddenGraph.v](HiddenGraph.v) interprets Prop by an
empty graph with just one element up to graph equivalence while
retaining distinguishable data in positive sorts. This rules out S(1).
[HiddenTransfer.v](HiddenTransfer.v) and [HiddenSafety.v](HiddenSafety.v)
independently retain rank uniqueness, sort injectivity and disjointness
of sort and product heads.

The two rejected histories in [Contrasts.separation](Contrasts.v)
agree on **every** numerical and symbolic S(v) query. Only levels
equivalent to zero pass. Yet one history is injective and the other
types all labelled programs and loses typing in one closed beta step.
This refutes using that entire spectrum alone as a general safety test.

[MixedOrder.mixed_order](MixedOrder.v) proves the exact order of
inclusion on constant-free judgments for the displayed representatives.

    empty  <  proposition selectors  <  S(1)  <  S(2)  <  …
           <  all numerical ranks  <  total collapse

The order concerns the context, both endpoints and their common type
all free of constants. [HiddenPure.v](HiddenPure.v) identifies precisely
the additional equation required by the Hidden case.
[IndexedErase.v](IndexedErase.v) eliminates the safe indexed signatures
and equation. The positive finite ranks and total collapse use the
[earlier two-branch histories](../next/SparseSpectrum.v). The initial
limit representative in MixedOrder is the [promotion example](../next/PROMOTE.md),
certified as `VEnvWF` only. [LimitOrder.history_order](LimitOrder.v)
now realizes the same chain entirely with declarative histories by
using a nonempty indexed family at the numerical limit. Neither order
theorem classifies all environments or all theories sharing those spectra.

## A single open typing test for universal programming

For **every** `VEnvWF E`, the following conditions are equivalent.

1. At universe-parameter count zero, in the context `P : Prop`,
   the term `λ x : ⊥, x` has type P.
2. Any two well-formed propositions in a common context are connected
   by a finite path of conversions, possibly at different sorts.
3. Every closed rendered untyped program inhabits every proposition.
4. This extends to open programs whose free slots contain proofs,
   with an arbitrary finite arrow tree on each lambda and on the
   output. Each leaf may denote a proposition depending on the
   ambient context. The shared leaf assignment shifts under binders.

[GenericProgram.v](GenericProgram.v) peels conversions at the identity's
body and lifts the variable's conversion path back through a product.
[LabelledProgram.v](LabelledProgram.v) proves the open result,
capture-avoiding beta simulation, exact weak-head reachability and
halting correspondence after labels are erased. Compatible reduction
has a forward simulation. Annotations can themselves reduce.
The fixed-domain selector equation suffices for all four conditions.
Under rank uniqueness it is also necessary.

In any such universal environment, [ProgramEscape.v](ProgramEscape.v)
and [ProgramCollapse.v](ProgramCollapse.v) prove equivalence of total
collapse, product cancellation, ordinary parallel beta soundness and
weak-head preservation with empty patterns. Even the stated cancellation
test at one closed pair of double probes suffices. In the enlarged Hidden
history, [HiddenStrategy.v](HiddenStrategy.v) relates typed loss of all
types to source weak-head halting for each relation between weak-head
and compatible reduction. Its classifier results concern closed source
programs on the specified Scott encodings.

## Independent experiments

[experiment.mjs](experiment.mjs) enumerates all 499 maps between
sets of sizes zero through four. Exactly the 89 injections admit every
binary minor on the observed fibres. Among 161,267 legal dependent
map, motive and minor combinations, 29,548 have solutions on the
observed indices with no total extension. An unobserved index can
demand a value in an empty set. These are finite JavaScript checks.

[Fibres.v](Fibres.v) proves the underlying criteria independently
for a function with constructive preimage search and decidable field
equality. Binary recovery on observed indices is equivalent to
injectivity. Total solutions for **all** legal dependent binary
specifications require exactly bijectivity. This set-level theorem
does not certify a LeanPort admission rule.

The separate machine and full-port audits remain open.
`full_port_complete=false` and `proof_acceptance=false`.
