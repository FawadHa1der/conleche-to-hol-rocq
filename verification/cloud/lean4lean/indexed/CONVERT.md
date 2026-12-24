# Certifying dependent bodies with computed types

Two different reductions matter when checking a function application.
First the checker's inferred operator type must expose a product.
Then its domain must agree with the argument type. We can now justify
both operations in a readable fragment of LeanPort. We also certify
values whose submitted signatures differ from the synthesized type.

A small example in [ExposeChecks](ExposeChecks.v) starts with an empty
environment. Here is the shape of the three safe definitions, omitting
universe annotations on signatures.

    Universe := Prop
    Arr      := Π X : Universe, X → X
    use      := λ f : Arr, λ X : Universe, λ y : ((λ T : Universe, T) X), f X y

* To see that X can serve as a domain, unfold its inferred type
  `Universe` to expose a sort.
* To apply f to X, unfold `Arr` to expose a product. Instantiate its
  dependent result with X.
* To pass y, compare X with the type-level identity applied to X,
  underneath all three binders.

`combined` runs public `infer` and `check_declarations` at fuel eight,
identifies the exact returned environment and constructs a certified
three-entry history. This needs one comparison sweep. With zero
sweeps the forecast fails. The version with `y : X` has a separate
all-fuels theorem, `all_depths`, giving the exact public inferred type
at every fuel at least two. The example uses no axiom declarations.

## What is certified

The proofs use the [actual reader](CallReader.v) for bound variables,
sorts, constants, applications, lambdas and dependent products.
Binders extend a list of assumptions. The semantic context must be
well formed. The prior executable environment must consist of
[supported chunks](PrefixMatchStream.v) and have a
[certificate](PrefixMatchBridge.v). This includes successful scanning,
a well-formed declarative history and product and sort injectivity
in the sense of `DefEqInjectivity`. The empty environment meets
these conditions.

### Comparing already typed terms

[ConvertSweep.sweep_sound](ConvertSweep.v) processes applications,
lambda domains and bodies, and product domains and codomains.
At a constant it follows the [alias chain](BodyOrder.v) for at most
the length of the environment. At an application it contracts a head
lambda after processing both children. The theorem gives readable
output and definitional equality at the **original type**, under
arbitrary local binder depth. A substitution or a newly exposed body
may leave more work. This is a proof about a bounded transformation.

`meet k` compares the trees with `expr_eqb` before any sweep, then
after each of at most k sweeps on both sides. It remembers early
success. Given typing of both sides, `compare_sound` proves equality at
the first type, even if their original types differ. `transport` casts
a typed term when the target is a type and the comparison succeeds.
These arguments use the history and injectivity hypotheses. They do
not apply to the [collapsing formula examples](SIGNAL.md).

Three controls in [ConvertChecks](ConvertChecks.v) pin down the scope.

* `through` resolves the earlier [beta gap](BodyBoundary.v) and
  demonstrates a comparison inside a lambda followed by a different
  comparison at the declaration boundary.
* `two_passes` substitutes a lambda into function position. One pass
  misses a public success, two suffice.
* `erasure` supplies a proof where the argument must be a proposition.
  A constant lambda discards it. A raw comparison succeeds in one
  sweep, while typing the header fails and public admission rejects.
  A raw reduction alone cannot validate a proposed signature.

### Exposed products and sorts

[ConvertGrade](ConvertGrade.v) plugs the new comparison into the
structural [grade](BodyCalc.v) at every application. Its `typed`
theorem derives declarative typing from successful synthesis.
`infer_typed` identifies the actual public type on success. This
first pass requires the product or sort to be visible syntactically.
[ConvertAdmission](ConvertAdmission.v) accepts a syntactic match with
the submitted header directly. For a converted match it separately
grades the header at a sort before transporting the body.

[ConvertStream](ConvertStream.v) handles sequences alternating
supported generated inductives and ordinary descriptions. `accepted`
starts from empty. `batch` applies to the actual `check_declarations`
on an already certified prefix. The proofs preserve the order and
length of the history extension, with one semantic entry per action.
[ConvertMore](ConvertMore.v) proves that larger comparison budgets
preserve every successful prediction and that all earlier syntactic
predictions survive.

In general **both prediction and actual acceptance are required**.
For example, prediction does not check freshness. There is one
important family where the converse is available.
[ConvertFamily](ConvertFamily.v) proves that one sweep classifies every
route and both selector indices of the previous binder experiment.
[ConvertExact](ConvertExact.v) proves that a prediction on this family
is realizable exactly when some public fuel accepts it. Adding the
[exact fuel condition](THRESHOLD.md) decides acceptance at a given
fuel, for arbitrary wrapper counts and binder depths.

### When a type needs to run

[Expose.derive](Expose.v) is a separate pass. It supplies each computed
type needed as a product or sort to public `whnf` with the predecessor
of the inference fuel. It checks the [passivity gate](RunHeadGate.v)
on those types. A filter selects which names may be reached. Its
selected transparent definitions must themselves pass the coverage
check. A filter that omits `Arr` loses the example above.

| Result | Premises and conclusion |
|---|---|
| `Expose.agrees` | For any supplied comparison, successful prediction at depth k and successful public inference at k + 1 return exactly the same syntax |
| `Expose.fast` | With `core_alpha_eq`, a successful prediction at positive depth k suffices for public success at k + 1 |
| [`ExposeTyping.typed`](ExposeTyping.v) | With `meet` and the semantic premises above, a successful prediction gives a readable term and type with a derivation |
| `ExposeTyping.checked` | In the same setting, any public inference success at the matching fuel carries that typing |
| [`ExposeStream.retains`](ExposeStream.v) | Trying this fallback retains all successful `ConvertStream` predictions |

The key step is `ExposeTyping.reveal`. From the derivation for the
original term obtain a sort typing for its type. Apply
[RunHeadReflect.public_sound](RunHeadReflect.v) to the reduction of
that type and convert the term using the resulting equality.
[The round and depth analysis](HEAD.md) explains why this method
keeps the actual public success test.

The fallback applies to safe definitions, theorems and safe opaque
values. It retains `ConvertAdmission.fit` at the signature boundary.
A non-syntactic match may therefore still fail when the submitted
header itself needs a hidden product or a computed sort. Axiom inputs
continue to use the earlier pass. Local definitions, general recursor
execution, native arithmetic and arbitrary declarations remain outside
the correspondence. See [continuation](ADVANCE.md) and
[replay](REPLAY.md). Both project acceptance flags remain false.
