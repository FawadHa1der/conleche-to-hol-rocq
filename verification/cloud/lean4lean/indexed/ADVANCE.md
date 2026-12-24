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
