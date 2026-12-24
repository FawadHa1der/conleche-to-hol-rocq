# Open indices for the Direct singleton

`OpenIotaHistory.computes` recovers both `i ≡ p : Prop` and
`F M m i (C p) ≡ m p : T` from a typing of the original call at T.
The well-formed context may be dependent. The motive, minor, result
type and derivation may use the whole environment. The theorem needs
no separate typing judgments for the indices and no comparison between
them. It uses a restriction on which constants occur in the telescope
and the two indices.

## What the restriction covers

Start with the generated Direct singleton in the empty environment.
`OpenIotaHistory.admitted` takes an actual `VEnvDeclsWF` history whose
subsequent declarations are definitions, opaques or examples. The
history is stored newest first. For each context entry and index,
`allowed` processes these declarations in that order.

* Expand a definition at every occurrence, instantiating its universe
  parameters. Later declarations can thereby refer to earlier ones.
* Require the name of an opaque declaration to be absent. Skip examples.
* Require the resulting expression to be constant-free. Bound variables
  are allowed.

The proof starts with `OpenIota.cancel`. A pure telescope remains
well-formed in the empty theory by `IndexedErase.indexed_pure` applied to
its successive typing judgments. Remove the recursor equation using
the ordinary definition presentation. Interpret the remaining family
by `fun p => p → p`. The telescope and both indices survive unchanged.
Inverting the interpreted applications gives the argument typings.
Product injectivity then reflects equality of the indices in the
empty theory, in that same telescope.

For transparent extensions, unfold the definition in the judgments
and the context. Apply cancellation in the earlier environment,
transport the equality back across the context conversion and use
the two unfolding equations. For opaque extensions the proof uses
an auxiliary transparent extension, then removes it and weakens the
earlier judgment into the opaque environment. The absence test keeps
the conclusion unchanged. No equation for an opaque constant is
assumed in the final environment.

## Checked examples and boundaries

* `OpenIotaChecks` compares `X f` and `X (fun x => f x)` where
  `f : Prop → Prop` and `X : (Prop → Prop) → Prop`. The sweep-based
  `meet` fails **at every budget** and in every environment. Eta gives
  the needed declarative equality. In the generated environment
  public checked equality accepts both the indices and the recursor
  against the returned field at fuel 20. A separate proof gives the
  declarative result at Prop.
* Two independent variables of type Prop cannot serve as those two
  indices for any well-typed Direct constructor call in the isolated
  generated environment. Substitution of the closed top and bottom
  propositions would identify a sort with a product.
* `OpenIotaStream` runs actual admission for Direct, identity on Prop,
  a transparent alias and an opaque alias. A call with supplied index
  `alias x` and major `C x` checks in a one-variable context. Public
  inference, WHNF and checked equality succeed at fuel 12. The proof
  uses graded synthesis with two sweeps to establish **source typing**.
  The history invariant then proves the branch equation at the
  inferred type. The opaque alias fails the index restriction.
  Submitting the transparent alias under a theorem header instead
  yields `Reject MalformedDeclaration`.

Compile `OpenIota`, `OpenIotaHistory`, `OpenIotaChecks`, then
`OpenIotaStream` after the typed iota modules. They include 25 named
assumption queries.

The invariant is sufficient. Its failure on an opaque index carries
no untypability conclusion. Histories with arbitrary earlier blocks
and indices containing the family itself after expansion remain
outside this result. A next step is to derive an admissible
interpretation relative to an earlier certified environment which
keeps its constants fixed. That would address streams where a type
family or definition already exists before Direct is installed.

`full_port_complete=false` and `proof_acceptance=false`.
