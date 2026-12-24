# What follows from a successful execution?

The three results here use the executable definitions from
[pinned LeanPort](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
They cover different sets of expressions. They share a reader from
concrete syntax to semantic expressions. See [replay](REPLAY.md) for
the joint kernel checks and [the collapse results](SHARED.md) for
the separate declarative family.

## One empty test can determine every fuel and environment

Take any expression e for which `read ps d e = Some E`. It can
mention constants or bound variables. Suppose public `whnf` succeeds
in the empty executable environment and empty local context at fuel f
and returns a lambda y. There exists m < f such that at **every**
fuel, in **every** executable environment and local context, with the
same universe names ps, the result is

| Fuel | Result |
|---|---|
| ≤ m | `Decline OutOfFuel` |
| > m | `Accept y` with the identical concrete lambda |

[ReadSubEmpty.empty_lambda_transfer](ReadSubEmpty.v) proves this
without a typing or injectivity premise. Successful empty execution
cannot depend on unfolding a constant or a local definition. The
observed head path is already a beta path. Dead subexpressions can
mention names whose meaning varies across environments.

* [ReadSub.read_instantiate](ReadSub.v) transports substitution of
  an open argument through intervening binders. [ReadSubAlpha](ReadSubAlpha.v)
  transports successful syntactic equality and bounded alpha tests.
* [ReadSubBeta](ReadSubBeta.v) maps an executable beta batch to a
  nonempty semantic weak-head path with arbitrary reduction patterns.
  With empty patterns it reflects single steps and proves equivalence
  of paths and weak-head normality.
* [ReadSubWhnf](ReadSubWhnf.v) counts machine batches until a lambda
  is reached. Absence of a semantic empty-pattern weak-head normal
  form implies all-fuel exhaustion in every ambient environment.
* [ReadSubEmpty.empty_lambda_iff](ReadSubEmpty.v) identifies reachability
  of a given semantic lambda with existence of a successful empty
  public run returning a lambda with that reading. The same file
  gives a counterexample when the first run uses a local definition.
  Variable zero evaluates to an identity from that binding at fuel
  two, yet the empty test reports a loose variable.

These results go beyond the [arrow-tree compiler image](MACHINE.md).
They leave general reflection of delta and iota, as well as inference
of arbitrary readable terms, open.

## Two independent costs on well-typed arrow programs

The term grammar in [Discard](Discard.v) consists of independently
annotated identities, application, and fully applied first and second
projections. The two argument types of each projection can be different
arrow trees. Every leaf denotes the closed proposition Π P : Prop, P.
The executable definitions use the corresponding concrete expression.
This restriction matters for the exact typing result.

Weak-head evaluation of an application pays for both subcomputations
and one application. A saturated projection consumes a single beta
batch and pays only for the selected branch. Typechecking must visit
both branches on a successful run. The recursive test `good` checks
every intermediate application and both projection arguments.
[DiscardInfer.inference](DiscardInfer.v) computes the precise threshold
and the first failure. A later argument need not be explored if an
earlier check already failed.

For any pair of grammar terms, [DiscardCheck.checked](DiscardCheck.v)
gives the outcome of `check_defeq` at every fuel. The cost includes
the bounded alpha shortcut, comparison of their types, and raw
conversion when reached. Under `VEnvWF`, `DefEqInjectivity` and
`VCtxWF`, [read_agreement](DiscardCheck.v) identifies acceptance
exactly with sufficient fuel and declarative equality of the two
readings at some common type. This also covers terms that evaluate
to an identity after ignoring a badly typed argument.

[DiscardGrid.independent](DiscardGrid.v) builds a well-typed term
for any k and n. A projection selects a chain of k identity
applications and discards an identity with a deep type. Its type
size crosses the 256-node shortcut. Comparing with the base identity
gives the following exact minimum accepting fuels.

| Public operation | Minimum fuel | Result |
|---|---:|---|
| `whnf` | 2 + k | base identity |
| `defeq` | 3 | true |
| `infer` | 3 + n | base identity's type |
| `check_defeq` | 3 + n | success |

Every smaller fuel gives `Decline OutOfFuel`. Either gap between
evaluation and checking can therefore be arbitrarily large while
the underlying typed equality still holds. The thresholds count fuel units. Elapsed time can vary independently.

### Arbitrary reduction behind a fixed rejection

Outside that grammar, place the divergent self-application Ω in
the first argument of a second projection. Put any scoped closed
payload in the second argument. [DiscardControl.erasure](DiscardControl.v)
shows that at fuel 1 + f the wrapped program has exactly the
payload's public weak-head result at f. A further application passes
the argument on to the payload with the same one-round delay.

For the bare wrapper with selected domain `target base` in
[DiscardControl.contrast](DiscardControl.v), and for the **applied**
wrapper with selected domain `target (target base)` in
[DiscardDiagonal.applied_profile](DiscardDiagonal.v),
raw conversion against the base identity returns true from fuel
three. Inference and checked comparison with any right operand reject
with `TypeMismatch` from fuel five. Below each threshold the response
is fuel exhaustion. The discarded Ω already forces the first failure.
The declarative application is untypable under the stated injectivity
and validity hypotheses. Raw conversion is therefore unsafe as a
standalone acceptance criterion.

[no_classifier](DiscardDiagonal.v) restricts the earlier Scott diagonal
to calls with precisely those all-fuel responses. A closed lambda
classifier receives the literal Scott code of the erased function.
The question is whether the function applied to its own code has
some successful public weak-head run. Even if the classifier is
required to work only for calls with this fixed profile, it cannot
always use Ω and the identity to reverse termination as specified by
`reverses`. This is a statement about that representation of a
classifier. The counterexamples to checking are deliberately ill-typed.

The separate [VM trial](tests/DiscardTrial.v) tests eight grammar
terms at eight fuel values, all 512 ordered checks at those fuels,
and a divergent control. It stays outside the paired manifests.

## Admission of checked application bodies

The new executable test in [BodyCalc](BodyCalc.v) covers bound variables, sorts,
constant instances, lambdas, dependent products and applications. Each product
or sort needed by inference must be syntactically exposed. The recursive
application rule compares the domain with the inferred argument type and
instantiates the codomain with the original argument. [BodyTyping](BodyTyping.v)
proves typed inference under correspondence and a readable local context.
When every comparison succeeds by bounded alpha, public inference accepts at
every fuel at least two. With unbounded syntactic comparison, the theorem
identifies and types the result whenever public inference succeeds. A 257-node
domain exhibits the difference at fuels two and three.

[BodyAdmission](BodyAdmission.v) and [BodyStream](BodyStream.v) handle raw
input declarations with their own signatures. Safe definitions, theorems and
opaque values require syntactic agreement between the inferred and submitted
types. An axiom requires its declared type to infer to a sort. New names must
avoid the primitive table. The static pass predicts the exact output of
successful admission and supports the four earlier generated forms. It does
not check freshness or recursor proposals. Both the static pass and the real
execution are premises. The batch theorem applies to
`check_declarations` itself. From the empty environment,
[BodyStream.accepted](BodyStream.v) recovers the exact history length,
a well-formed declaration history, a successful scan, signature
correspondence, injectivity and the consequences in
[SingletonBridge.sound](SingletonBridge.v). In particular, selector
equality holds exactly at levels equivalent to zero. The generated
blocks are limited to Direct, Wrapped, Hidden and the earlier small
two-constructor block. The proof supplies no admission path for
the generalized histories in [SHARED.md](SHARED.md).

[BodyChecks](BodyChecks.v) certifies seven events with twelve concrete
declarations and seven equations. The two generated steps use fuel two. The plain
steps accept at every common fuel at least two. A duplicate header
passes the preliminary test and fails the public duplicate check.
The Direct constructor receives a
polymorphic proposition defined using the dual family. Another proof applies
a dependent identity to its type and then its value. A separate test with
a wrongly typed argument declines at fuel four and rejects at five. Replacing
the premise definition by an unsafe one preserves signatures and blocks inference.

[BodyOrder](BodyOrder.v) assigns a birth index to each name in the scanned
history. Every successful bare-constant unfolding strictly decreases it, since
a typed alias must refer to an earlier declaration. The number of concrete
entries suffices to reach a stable endpoint. [BodyConversion](BodyConversion.v)
transports typing along the chain in a well-formed context and compares
endpoints by syntax. This rule covers an additional conversion at a submitted
header or at the root of a closed application. Interior comparisons still use
the syntactic test. [BodyConvertedChecks](BodyConvertedChecks.v) handles three
successive unfoldings before a theorem admission at fuel four and application
inference at five. The crossed index rejects at seven.

[BodyBoundary](BodyBoundary.v) supplies controls in both directions. A raw
self-reference passes reconstruction and corresponds at the signature level,
yet loops forever under bare-constant unfolding. It has no certified history.
A beta-redex in a legitimate theorem header passes actual admission and falls
outside the endpoint comparison. A next step is to extend the comparison under
binders and combine alias unfolding with typed beta at the head. The present
measure bounds consecutive bare-constant unfoldings only.

### An admission experiment under binders

[BodyTrial](tests/BodyTrial.v) varies three counts. Let d be the
number of aliases from 0 through 3, k the number of intervening
unused proposition binders and j the number of identity beta
wrappers. A theorem returns its first bound variable underneath
those k binders. Its independently supplied product type ends at
the wrapped alias. The negative control interchanges the two
constructor indices in the domain.

An extra unfolding need not cost extra fuel. For k = 2 and j = 3,
the directly wrapped proposition exhausts fuel 8 and succeeds at 9.
Putting **one alias** inside the wrappers succeeds at 8. The
opposite index exhausts 8 and rejects at 9 with that alias.
The trial includes a closed finite example of these outcomes.
They rule out simply adding the number of aliases to the predicted
threshold.

The fitted threshold in the file matched all 480 cases for
k = 0…5 and j = 0…9 at fuels 0…19. A separate range of 240 cases
with k = 6…11 and j = 10…14 matched at five boundary and control
fuels each. That gives 10,800 public admission calls. Exploratory
runs at much greater binder depth were interrupted due to VM cost.
A [proved replacement for the zero test](ZERO.md) subsequently
let the deeper runs complete through 140 binders. The fuel formula
has no general proof and the trials are outside the archived counts.
