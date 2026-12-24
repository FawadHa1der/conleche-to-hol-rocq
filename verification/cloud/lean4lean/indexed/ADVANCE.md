# Continue from the open iota and exact observation proofs

Keep `research/dependent-observers`, preserve all historical evidence,
and leave Pages aside. Compare both directions against the remote
before editing. The 195-target full-port job remains separate.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## New results to build on

1. [Arrow programs and active recursors](IOTARUN.md) proves public
   weak-head halting equivalence and output correspondence under
   arbitrary finite stacks of generated singleton eliminators. Delays
   in the major share fuel with the continuation. The exact threshold
   depends on order. Arbitrary labelled **typing** still requires the
   identity test. The actual certified stream excludes this test.
2. [Typed iota](TYPEDIOTA.md) reduces validity of the constructor-field
   branch for all motives and minors to cancellation of the family B.
   [Open indices](OPENIOTA.md) proves the needed cancellation for a
   dependent context and indices that become constant-free after
   transparent expansion. It covers Direct from empty and subsequent
   definition, opaque and example histories under the stated restrictions.
   The eta witness eludes every finite beta/delta sweep.
3. [One fresh recursor](PROBE.md) classifies all extension budgets for
   the fixed typing observation. A spare binary name changes the answer
   at budget one. [Sort and product criteria](CUTVIEW.md) include the
   sharp two-unary bound. Compare [signal](SIGNAL.md), [guards](GUARDS.md)
   and [the optimal escape bound](EscapeCap.v).
4. [Automatic admission](AUTO.md) proves that successful preparation
   implies public acceptance and a certified history for the supported
   ordinary declaration fragment. See also [conversion](CONVERT.md),
   [binder fuel](THRESHOLD.md) and [the public round cap](HEAD.md).
   The safe stream theorem excludes collapse. We have no accepted
   collapsing history.

## Recommended next proof

**Recover a typed nested reduction from a public computation.**
Begin with `IotaRun.core_frame`, `IotaRunCost.public_stack` and
`TypedIotaBridge.tail`. Preserve the original typing through each layer,
including the trailing argument, and pair it with the actual next
machine state. Make the induction measure the layer list first. In a
first version require a typed beta/delta path from each major to a
constructor and a separate gated run at the end. Then derive each
major path from its public reduction by `RunHeadReflect.public_sound`.
Replace per-layer index comparisons with `OpenIotaHistory.computes`
when its history and purity criteria hold. Test a dependent motive
and a non-proof target so proof irrelevance alone cannot finish.
Retain the ill-typed crossed-index control from `IotaRunImage`.

For stronger cancellation, start with a certified prefix **before**
Direct. Preserve the preceding constants when interpreting the new
family as the identity-arrow family. Account for the earlier equations
and context validity. A second path is to test indices that mention B
after unfolding. The interpretation used for pure indices changes
those expressions. A proof for them needs a reflection argument.

For admission, target the positive-budget conversion gap isolated in
[AutoChecks.limits](AutoChecks.v). For spectra, try reconstructing the
codomains of two arbitrary equal products when S(1) fails. Separating
sorts from products alone does not prove that property.

## Replay and recovery

Use [REPLAY.md](REPLAY.md). This run saw 17 GiB host memory, a 16 GiB
cgroup limit, no swap, five visible CPUs with four CPUs of quota and
5.9 GiB free workspace disk at startup. Check again before building.
The two environment scripts and arity parents below were still usable.
The scratch stems for the latest pairs are `observe`, `probe` and
`oracle` under `/workspace/scratch`, with suffixes `-v1` and
`-reproduction-v1`. Check the result manifests and review the trees
before relying on them. A successful compiler log alone is insufficient.

---

The following plan is historical. The conversion, guard search and
active-head work above supersede several of its proposed tasks.

# Continue from shared levels and application bodies

Use `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. Check local status and history
before fetching the research branch and comparing both directions.
Keep newer work, all historical manifests and the original audit
inputs. Leave GitHub Pages aside. The [full-port handoff](../../CONTINUE.md)
and the paused 195-target job are separate. Maintain
`full_port_complete=false` and `proof_acceptance=false`.

## Read and verify

Start with [the single-recursor reduction](CNF.md), [the general
classification](SHARED.md) and [the new execution results](CORRESPONDENCE.md).
These follow the [earlier plan](RESEARCH.md) at `8e793101c`.
The question about shared input levels now has an exact decision
procedure, an optimal bound on retained entries and a reduction
from Boolean satisfiability. The requested extensions to projection
programs, open substitution and declaration bodies are checked under
the listed hypotheses. No result here bridges a collapsing declaration
to successful executable admission.

Use [REPLAY.md](REPLAY.md) for verification, including the historical
series. Review alone does not invoke Rocq. Recheck resources and
tool locations. This run saw 17 GiB of host RAM, a 16 GiB cgroup
limit, no swap, five visible CPUs with four CPUs of quota and about
6.5 GiB free disk at the start. The pinned LeanPort checkout was at
`/workspace/leanport`. Two Rocq 9.3.1 extractions were available
through `/tmp/sid/env` and `/tmp/toolchain-v1/env`. Their respective
parent trees were `/tmp/arity-v1` and `/tmp/arity-reproduction-v1`.
The latest pairs are
`/workspace/scratch/rank-v1` and `/workspace/scratch/rank-reproduction-v1`,
and separately `zero-v1` and `zero-reproduction-v1` under the same root.
The `shared*` and `cnf*` scratch prefixes are preliminary attempts
described in the replay notes. Use fresh scratch directories when
extending the replay.

## Highest-value next correspondence

**Combine beta and delta conversion under binders.** This would bring
the public admission proof closer to handling ordinary dependent
function bodies with named types.

1. Start at [BodyBoundary.beta_gap](BodyBoundary.v). The concrete
   theorem is admitted with a beta redex in its header. The current
   endpoint comparison returns false. First derive a typed head beta
   step for the readable fragment, using [ReadSub](ReadSub.v) and
   [ReadSubBeta](ReadSubBeta.v). Require evidence of a typed redex.
   A raw weak-head path in isolation has no domain check.
2. Generalize [BodyConversion.transport](BodyConversion.v) from closed
   readback to the local binder depth. [BodyTyping.deepen](BodyTyping.v)
   can transport closed constants under extra binders. For a recursive
   comparison of products, use a proof of domain equality to move to
   a common extended context before comparing codomains. Keep a
   separate budget for beta. [BodyOrder.drops](BodyOrder.v) bounds
   only consecutive bare-constant unfoldings. A beta step can expose
   another constant whose chronological rank is larger.
3. Target the public `admit` examples in [BodyTrial](tests/BodyTrial.v).
   For long right-nested products use [the certified direct test](ZERO.md)
   and rewrite by `ZeroFuel.same_admit` before VM evaluation. The
   [deep experiment](tests/DeepTrial.v) demonstrates this through 140
   binders. The replacement is exact for every fuel and all inputs.
   Start with just one beta wrapper and the earlier alias chain.
   Require the rejection control with the opposite selector. Then
   transport the extended conversion through `BodyCalc.grade` at
   interior applications, and through [BodyStream.batch](BodyStream.v).
   Preserve the real admission premise. The duplicate and unsafe
   controls in [BodyChecks](BodyChecks.v) preclude treating syntax
   as a substitute for admission.
4. For general executable reduction, [ReadSubEmpty](ReadSubEmpty.v)
   solves empty test runs ending in a lambda. Combine a first delta
   head with the certified scanner before attempting full delta and
   iota reflection. Use the cycle in [BodyBoundary](BodyBoundary.v)
   to test the need for chronological history. A successful rebuild
   with matching signatures can still have a self-loop.

## Other concrete research directions

* **Efficient level witnesses.** [SharedSearch](SharedSearch.v)
  enumerates bounded grids. [shared.mjs](shared.mjs) computes affine
  maxima separately on each zero pattern. Formalize the latter by
  induction on levels. On a fixed pattern positive variables range
  from one upwards, and each active input occurrence bounds one
  variable by the cut minus its successor offset. Decide each
  output occurrence against those bounds. Construct actual small
  certificates for complete coverage and escape. [SharedCNF](SharedCNF.v)
  explains why testing just the all-positive pattern cannot suffice.
  The formalized SAT reduction counts level constructors. A complexity
  theorem would also need an explicit encoding and cost model.
* **Injectivity when no first crossing exists.** Even the single
  shared-variable identity motive v(u) = u is unresolved. A rank-zero
  spectrum rules out the universal typing witness. To derive positive
  cancellation one still needs to handle an arbitrary dependent motive.
  A negative answer should identify a particular failed field of
  `DefEqInjectivity`.
* **Scope of contextual equivalence.** [SharedContext.context_exact](SharedContext.v)
  is exact for selector equations after adjoining recursors to one
  block. Look for a separating constant-free dependent judgment with
  matching profiles, or a logical relation that transports more
  judgments. Keep later arbitrary declarations distinct from the
  common addition operation.
* **Arbitrary admission prefixes.** The negative crossed-index argument
  for the original small block still uses a particular environment.
  Extend the semantic interpretation to preceding rules, or find an
  explicit reason the corresponding result fails for a wider prefix.
