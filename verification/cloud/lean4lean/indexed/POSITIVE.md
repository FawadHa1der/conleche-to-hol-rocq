# Certifying beta conversion under binders before admission

One sweep can prove a conversion whose public execution needs arbitrarily
large fuel. A two-definition batch exhibits this effect at a local
variable. The same algorithm certifies it at the **least** sufficient
public fuel.

## Exact family

First define Universe as an abbreviation for Prop. Take a local
X of type Universe and write

    box 0 X     = X
    box (n+1) X = (λ T : Universe, T) (box n X)

The second declaration has a fixed body and a varying signature.

    body        = λ X : Universe, λ x : X, x
    inferred    = Π X : Universe, X → X
    submitted j = Π X : Universe, box (j+1) X → X

[PositiveSpine](PositiveSpine.v) proves that a structural sweep contracts
the entire tower by sweeping each argument before contracting its
parent. Zero sweeps cannot identify the local with a nonempty tower.
The checker processes head redexes in a different order. Each wrapper
uses one predecessor step, and inspecting the local uses one more.
The proof checks the shortcut and proof-irrelevance branches too.

| Operation | Exact least budget |
|---|---:|
| Semantic comparison of X with box (j+1) X | 1 sweep |
| Cheap core reduction of the tower to X | j + 2 |
| Comparison method in the local context | j + 3 |
| Public batch from empty | j + 5 |

The two extra steps in the final row come from the enclosing products.
[PositiveFamily.run](PositiveFamily.v) gives the result for every j and
every public fuel. Below the bound the batch returns `Decline OutOfFuel`.
At and above it the batch returns exactly the two specified declarations.
`prepared` proves that for any positive sweep budget b, preparation at
parameter k succeeds exactly when j + 3 ≤ k. Its predicted public fuel
is k + 2. The theorem `certified_at` supplies the reconstructed certified
history and `sound` for every j at the threshold. This is a proof for
all sizes. The body and stream contain no input axioms.

## General sufficient procedure

[PositiveBatch.from_empty](PositiveBatch.v) proves that whenever
`prepare b k [] inputs = Some ds`, public `check_declarations (k+2)`
accepts with exactly ds and a certified history of the same length as
the input. The more general `batch` allows a certified prefix satisfying
`chunks`. Supported inputs are the ordinary safe axioms, definitions,
theorems and opaques from [automatic admission](AUTO.md).
No admission or public conversion success premise is required.

* [PositiveCompare.route_ok](PositiveCompare.v) certifies both normal
  and eager comparison modes. It allows the alpha shortcut, recursively
  compares matching lambda or product binders in the correct local
  context and handles a comparison containing a top-level application
  if the true shortcut is disabled, the proof-irrelevance probe returns
  no decision, and both cheap core results pass the first alpha test.
  It calls the actual probe and core methods. It stops before offset,
  congruence and lazy delta processing.
* [PositiveInfer.typed](PositiveInfer.v) uses this operational test and
  the separate [typed sweep](ConvertSweep.v) at each application.
  The argument determines the checker mode. Successful synthesis
  implies public inference of the same type. With certified history and
  a readable well-formed context it also gives the declarative typing.
  The computed gate and WHNF exposure handle hidden sorts and products.
* [PositiveAdmit.extends](PositiveAdmit.v) applies synthesis to the
  signature and body. The final comparison runs in the inferred-type,
  submitted-type order. Because both have typings, their sweep equality
  can transport the body across the signature boundary. Freshness,
  scoping, theorem proposition checks and primitive exclusions follow
  the ordinary batch policy.

[PositiveChecks](PositiveChecks.v) closes the concrete gap in
`AutoChecks.limits`. At public fuel 8 a single sweep suffices for
`ExposeChecks.full`, including a beta comparison underneath three
binders. The alpha-only and zero-sweep preparations both fail.
The ordinary and beta versions of the signature and body can also be
crossed in both directions at public fuel 10. The boxed signature can
be used as a theorem. Declaring the universe abbreviation itself as a
theorem fails with `MalformedDeclaration`, and a repeated definition
fails with `DuplicateDeclaration`. The earlier eight-step mixed stream
also passes preparation at public fuel 4.

## Scope

Only the particular two-definition family has the exact threshold
proved here. The general procedure can miss genuine successes. A
next target is the alias family in [BinderFuel](THRESHOLD.md).
At a nontrivial alias, cheap reduction leaves a constant and the first
alpha check can fail. [PositiveTrial](tests/PositiveTrial.v) proves the conjunction
below by reflexivity. Its separate recursive check covered 411
libraries and reported no axioms. It has no pinned manifest and is
excluded from the 38 named probes. Here env is `BodyConvertedChecks.env` and the input
is `BinderFuel.example ViaP 2 3 true`.

    meet 1 env [alpha] (inferred 2 true) (header ViaP 2 3 true) = true
    route NormalReduction 8 env [alpha] empty_context
      (inferred 2 true) (header ViaP 2 3 true) = false
    prepare 1 6 env [input] = None
    admit 8 env input = Accept (returned ViaP 2 3 true)

Extend the operational certificate through a bounded number of lazy
delta steps and compare its budget with the known alias thresholds.
Keep the independent semantic comparison and the
[eta counterexample](OPENIOTA.md).

Compile PositiveCompare, PositiveInfer, PositiveAdmit, PositiveBatch,
PositiveChecks, PositiveSpine and PositiveFamily in that order above
the observation modules. The seven files include 38 named assumption
queries.

`full_port_complete=false` and `proof_acceptance=false`.
