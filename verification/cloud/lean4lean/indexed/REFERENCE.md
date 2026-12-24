# Named calls, admission and the separate WHNF limit

**Later result.** [Equality on named arrow programs](CALLS.md)
extends the inference results below to public equality and
separates the role of typing from the WHNF round limit.

A definition can pass the public checker and have a certified
declarative history even though asking the same checker for its
body's weak-head normal form (WHNF) times out at **every** depth
fuel. The body can consist entirely of typed calls to an earlier
identity. This is a consequence of a second bound in this LeanPort
revision. It does not imply divergence of the term or inconsistency
of the type theory.

## What the reference changes

Use the [original bottom interpretation](BOTTOM.md) of the
[arrow programs](../arrows/README.md). Every leaf is ∀ X : Prop, X.
Take an earlier name n, with no universe parameters, whose lookup
returns the translation of A → B as its type. Write n(t) for the
application of that constant to the translation of a local program t.
The annotations, A and B can be arbitrary finite arrow trees.

[ReferenceType.principal](ReferenceType.v) proves the following
statement under VEnvWF, DefEqInjectivity and a typing of the constant
at A → B. The context is a translated telescope of assumptions.

    n(t) has type Y
        iff t synthesizes the shape of A
        and the translation of B is definitionally equal to Y.

This theorem permits loose or ill-typed source arguments in the
question. The synthesis test then rejects them. Its necessity proof
inverts application, compares the inferred operator type against the
declared one using uniqueness and product injectivity, and uses the
[bottom synthesis theorem](BottomProgram.v) for the argument.

In [ReferencePublic](ReferencePublic.v) the semantic assumption on
the operator is derived from the **actual** checker lookup and a
certified history. A certificate includes readable declarations,
declarative well-formedness and injectivity. The public results use
an empty universe parameter list. Let S be the result and cost of
[applying the known arrow signature](BottomCost.v) to the analysis
of t. The lookup shares the application's inference step.

* Public inference accepts some type iff 1+cost(S) ≤ f and the
  application is declaratively well-formed.
* Public checking against a translated C succeeds iff
  [BottomCheck.price](BottomCheck.v) of S and C is at most f and
  the application has type C.

The result formulas, including errors and timeout, use lookup alone.
For an identity declaration [ReferenceInfer.inline](ReferenceInfer.v)
and `checked_inline` give the same inference and checking results as
the local identity at **every** fuel, even for a hidden body. In
particular applying the name of I_A to I_A rejects at 6+L(A).
Retagging the operator to I_(A→A) restores the earlier success
threshold.

## Histories with dependencies

[ReferenceHistory](ReferenceHistory.v) derives lookup from membership
anywhere in a successfully installed mixed [batch](BottomRun.v).
No later name shadows a successful entry. The specialized identity
packet uses the constant-false label map, which plain packets ignore.
The general lookup lemma works for any packet.

[ReferenceAdmit.admission](ReferenceAdmit.v) gives an exact executable
test for adding the body n(t) with header C as a definition, theorem
or opaque declaration. The new name must be fresh and outside the
reserved names. The local argument must synthesize the domain shape,
the result shape must match C, and fuel must cover both the header
floor and checking price. The returned environment contains the
actual call. [ReferenceExtend.bridge](ReferenceExtend.v) replaces
the shape conditions and freshness by certification of that exact
extended environment. Peeling the new declaration recovers scope and
freshness in the reverse direction.

[ReferenceRun.replay](ReferenceRun.v) iterates these steps over
arbitrary finite lists **in execution order**. The initial environment
must consist of recognized declaration blocks. Each step has a body
of the stated form and must name a matching arrow signature in the
preceding syntactic environment. The link condition does not assume
successful admission, typing, fresh target names or enough fuel.
A later call may use an earlier result when its header is an arrow.

    realizable initial history and successful check_declarations
      iff the returned environment equals the syntactic installation,
          the result has a certificate,
          all target names are permitted,
          and fuel covers the maximum individual price.

The justified scope is one global head with a local argument per
step. The result does not license arbitrary unverified histories or
a forward reference. The separate chain theorem below permits nested
calls to a single name.

## Why more depth fuel can fail

For actual WHNF, declaration **kind** matters.
[ReferenceWhnf](ReferenceWhnf.v) proves that definitions, including
ones marked HintOpaque, and theorems open. Opaque declarations and
assumptions retain the head. Bare identity references cost one and
applications to a local identity cost two. For a scoped program t
under assumption slots, [ReferenceWhnfProgram](ReferenceWhnfProgram.v)
proves that a transparent n(t) at fuel f+1 gives exactly the result
of evaluating t at f. Hidden heads stop without evaluating t. The
transparent case therefore preserves the halting and nonhalting
equivalences with the erased source program.

Now let n store the transparent I_(B→B) and put

    x₀ = I_B
    x_(d+1) = n(x_d).

[ReferenceWhnfChain](ReferenceWhnfChain.v) computes two independent
requirements. To reach I_B from x_d the public checker needs

    depth fuel ≥ 1 + min(2,d)
    local round budget ≥ d+1.

The first round unfolds the name. Each following round can contract
beta and unfold the next name. The last one returns the identity.
Each round gets a fresh core depth budget. The pinned LeanPort
`WhnfPolicy.v` fixes normal reduction at 100,000 rounds and eager
reduction at 1,000,000. Public `whnf` uses the normal policy.

For every positive d, [ReferenceWhnfTyped](ReferenceWhnfTyped.v)
proves public inference and checking succeed exactly from
1 + bill(B→B,B→B), independent of d. It also reads the actual
executable chain into the declarative language and proves typing.
[ReferenceCap.boundary](ReferenceCap.v) takes any certified environment
with the specified open identity lookup and an available nonreserved
new name. It proves successful admission as a new definition, a
certificate for the extended history, successful inference and
checking, and WHNF exhaustion for **every** depth fuel when
d ≥ 100,000. This concerns the finite-round procedure at the pinned
revision. It makes no assertion that native Lean has the same behavior.

## Finite controls

From the lean4lean directory, point `TREE` at a checked tree containing
the upstream LeanPort objects. Each generator can also run alone with
`--check`. The generated examples have no Joint imports.

```sh
work=$(mktemp -d)
node indexed/reference.mjs --check --emit > "$work/ReferenceControls.v"
node indexed/rounds.mjs --check --emit > "$work/RoundControls.v"
(cd "$work" && rocq compile -noglob -q -Q "$TREE/LeanPort" LeanPort ReferenceControls.v &&
  rocq compile -noglob -q -Q "$TREE/LeanPort" LeanPort RoundControls.v)
```

The reference simulation exercised 2,010 cases and 268,515 readings,
including missing names, reserved names, duplicates and universe arity.
Its 71 generated Rocq examples include 18 two-declaration installations.
The round simulation produced 576 small readings and eight admission
examples in 24 Rocq examples. Each file compiled against both bottom
trees with matching object bytes. The 18 large boundary simulations
ran in JavaScript only. The general limit follows from induction and
[recursive kernel replay](REPLAY.md), independently of those runs.
