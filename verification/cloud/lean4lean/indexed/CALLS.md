# Equality on named arrow programs

A common weak-head normal form is neither necessary nor sufficient
for the public equality check on these inputs. Both directions have
explicit examples. The failed sufficiency direction involves an
ill-typed application in a certified environment. It gives no
counterexample to soundness of the public checker.

## Checked equality and the history it needs

Use the [bottom interpretation](BOTTOM.md) and the [named-call
setup](REFERENCE.md). A leaf denotes ∀ X : Prop, X. The operator n
has a monomorphic declared signature A → B, with arbitrary finite
arrow trees. The argument t and a second local program u can be any
source terms of the translated grammar, including malformed ones.
The local context is a translated telescope of assumptions.

[CallEqualPublic](CallEqualPublic.v) covers the checks of n(t)
against u, u against n(t), and n(t) against m(u). The two global
names may agree or differ. With the specified checker lookups, it
predicts the exact result for every fuel f. The rule in
[CallEqualCost.assess](CallEqualCost.v) first charges for inference
in operand order. Failure on the left can end the check before the
right is examined. For two inferred types it also charges for type
comparison and, if they match, for the raw term comparison. Fuel
below the computed threshold gives `Decline OutOfFuel`. At or above
it the check returns the computed rejection or success.

The equivalences `forward_exact`, `backward_exact` and `pair_exact`
also take a certificate connecting that checker environment to the
declarative history. Each identifies public acceptance with adequate
fuel **and** `VIsDefEqU` at universe arity zero in the translated
context. [CallEqualSemantic](CallEqualSemantic.v) handles the typing
inversions and proof irrelevance. The actual certificate supplies
well-formed declarations and the injectivity premise. No blanket
injectivity result for arbitrary LeanPort environments is inferred.

For a nonempty path of successful public checks at common fuel f,
[CallEqualPath.direct](CallEqualPath.v) proves that both endpoint
orders succeed at f whenever either endpoint is syntactically an
application. For arbitrary endpoints `path` gives both orders at f+1.
The path stays in one environment and context, with vertices from
[CallEqualEdge.item](CallEqualEdge.v). That grammar permits translated
local programs and one named application to a local program. The
operational statement needs lookup facts for named vertices and no
history certificate. It does not assert unrestricted transitivity of
fuel-bounded checking.

## Repeating the same name

Let I be the local identity on B. Start from I and apply a name n
to the previous term d times, for any d ≥ 1. Suppose n has type
A → C. [CallChainPublic.numeric](CallChainPublic.v) proves that
either public comparison order with I succeeds exactly when both
A and C have the shape B → B and f reaches the following threshold.

    repair(B) = max(3 + right_depth(B), 1 + bill(B → B, B → B))

Here `bill` is the [bottom comparison cost](BottomCompare.v).
The threshold is independent of d. It measures the checker's fuel
argument. Runtime can still grow with the amount of work. With a certificate,
[CallChainPublic.public](CallChainPublic.v) replaces the shape
condition by the corresponding declarative equality in each order.
[CallChain](CallChain.v) gives the full result including insufficient
fuel and failed type comparisons.

For the translated identity at B → B stored under n,
[CallChainCap.common](CallChainCap.v) characterizes the existence
of a common public WHNF. It requires an opening declaration and
d strictly below `normal_whnf_rounds`, here 100,000. A definition,
including one with HintOpaque, or a theorem opens. An assumption or
opaque entry leaves the head stuck. At and above the round limit
an opening chain exhausts WHNF at every depth fuel. Both checked
equalities still succeed at `repair(B)`. The [earlier admission
result](ReferenceCap.v) explains why this is relevant to accepted
programs.

For the converse, [CallChainNegative.counterexample](CallChainNegative.v)
starts with the empty environment and admits a definition with
HintOpaque. Its type is B → (B → B) and its value is the constant
function λ (_ : B), I. The environment has a certificate. At every
positive nesting depth, passing I as the first argument is a type
error. Reduction discards that argument. At the exhibited fuel both
sides reduce to I, both raw comparisons accept true, and both public
comparisons reject with `TypeMismatch`. At every compatible
certified history the nested application has no declarative typing.
The theorem quantifies over the tree and depth.

## How much work a fuel unit can hide

[CallEqualWork.cost](CallEqualWork.v) counts calls in the strict
evaluation of the nested imax rule at offset zero on `BottomLevel.rank`.
Let R be the tree's right depth. The instrumented count includes
the root and calls at fuel zero. It is exactly

    2^(1 + min(f,R)) − 1.

At f=R and f=R+1 the count is the same but only the latter succeeds.
The direct depth-32 computation was interrupted because expansion
was slow. At that depth the formula gives 8,589,934,591 calls in
this model. A runtime benchmark would also need to account for
implementation optimizations. The module proves a
single-spine shortcut with fallback preserves `level_equiv` for all
levels and fuel, then uses it to check the large boundary. No
production checker code changed.

## Independent controls

Run `node indexed/callequal.mjs --check` from the lean4lean directory.
The finite interpreter exercised 21,226 pairs over 204,716 fuel
rounds. There were 1,630 cases with eventual raw true and public
rejection, 12,142 with unequal raw thresholds in the two directions,
and 325 with different public error outcomes. The sample includes
intentionally invalid inputs.

For a direct finite comparison use an unused directory and a
verified cells parent from the [replay guide](REPLAY.md).

```sh
node indexed/callequal.mjs --emit > "$WORK/CallCases.v"
(cd "$WORK" && rocq compile -noglob -q -Q "$PARENT/LeanPort" LeanPort CallCases.v)
```

Both compiler installations accepted the same 106 generated examples
with 672 selected rows and four checks per row. Direct examples
stop at right depth 14. Source SHA-256 is
`750b7df8d11f6fd2cc538d95df50e95f354566acf055518af1e9eaa6a2d1fdeb`.
The two local objects had SHA-256
`d6191f1b118e3206decdd7eddf87a7c1065abf04b27c43e4bbaa3e3c676b0d1d`.
These finite controls are outside the archived theorem count.

## Scope left open

This advances the correspondence for the original
[arbitrary-arrow construction](../arrows/README.md) on a particular
translation, an all-local argument grammar and the repeated-name
family. Heterogeneous nested calls still need their own proof.
The equality theorems by themselves give no operational simulation
of the universal machine. Keep both project acceptance flags false.
