# Continuing after the selector and admission proofs

**Latest work.** [Public reduction with nested recursors](../indexed/NESTED.md),
[cancellation without index comparisons](../indexed/FAMILY.md),
[beta admission under binders](../indexed/POSITIVE.md) and
[dependent product cancellation](../indexed/PRODUCT.md) are covered in the
[continuation guide](../indexed/ADVANCE.md) and [verification instructions](../indexed/REPLAY.md).
The earlier checkpoints follow.

**Previous checkpoint.** Read [the next proof target](../indexed/ADVANCE.md),
[arrow evaluation](../indexed/IOTARUN.md), [open iota](../indexed/OPENIOTA.md),
[the sharp observation theorem](../indexed/PROBE.md),
[automatic admission](../indexed/AUTO.md) and [replay](../indexed/REPLAY.md).
Earlier checkpoints follow.

**Earlier continuation** — [next questions](../indexed/ADVANCE.md),
[shared levels and sharp bounds](../indexed/SHARED.md),
[Boolean encoding](../indexed/CNF.md),
[executable correspondence](../indexed/CORRESPONDENCE.md) and
[paired recursive checks](../indexed/REPLAY.md). The historical
instructions and open questions below describe the earlier checkpoint.

Work on `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. Fetch and compare with the remote
before changing anything. Preserve later changes, earlier source pins
and original audit inputs. GitHub Pages is independent of this work.

Read [the scope table and main results](README.md),
[the symbolic counterexample](PROMOTE.md),
[the executable gate](SINGLETON.md) and [the replay guide](REPLAY.md).
The old [higher bounded question](../bounded/CONTINUE.md) is settled.
On the actual two-constructor histories the cutoff is exactly the
motive ceiling. The much broader `VEnvWF` question has a different
answer. A theory can collapse on **all** legal judgments with no free
universe variables and still fail a symbolic selector equation.

## Highest-value open correspondence

**Project an admitted indexed singleton into the declarative model.**
Start with `Singleton.Direct`. This is a successful large-elimination
example with a nonproof field. The field itself is visible in the index.
Compare it with Wrapped, which has the same family and a convertible
constructor type but a different generated recursor. The existing
[two-branch projector](../admission/Project.v) fixes its own arities
and names. It cannot simply be applied to this block.

1. Read the generated signature and rule from the declaration list
   in `Singleton.block`, translate both with the same parameter
   mapping and reconstruct the rule LHS using the actual index and
   constructor. Prove the translation agrees with compiler output for
   every successful proposal using `Singleton.recursors_forced`.
   Explicitly check the major argument and de Bruijn indices in the
   branch. A recursor-arity equality alone does not establish this.
2. Try the pinned `VEnvDeclsWF` obligations for this one projected
   block. If a premise fails, isolate which premise fails with a
   checked example. If the history exists, seek a semantic
   interpretation of the generated equation. `ConstantGraph.sound`
   separates signature validity from equations. A possible test is
   to interpret an indexed constructor proof by the empty graph and
   the eliminator by application of its minor to the explicit index.
   Check continuity, dependent typing and substitution before drawing
   conclusions. The index must carry enough information for the
   returned value even when proofs are irrelevant.
3. Test for S(1) using the general `Graph` obligations or a new
   discriminator. Excluding S(1) alone gives neither general
   injectivity nor compiler soundness. For an actual safe recursor
   with data, retaining neutral heads and proving product cancellation
   are separate tasks.

## Further falsifiable questions

* **Widen the reopening proof.** `HeadGap.outer` is a successful
  constructor whose raw head is a lambda. Try a syntactic predicate
  containing the direct heads and identity wrappers only at the end
  of the Pi telescope. Extend `Reopen.raw_telescope` with a lemma on
  the actual fuel consumed by `whnf`. Test inner beta redexes too.
  Rewriting through arbitrary definitional equality would identify
  inputs with demonstrably different gate verdicts. Check possible
  delta and native reductions and the change of environment explicitly.
* **Separate computations from abstract equations.** `Promote.E`
  is a finite `VEnvWF` counterexample with two selector-pattern
  equations. Determine whether an analogous unbounded numerical
  spectrum without symbolic collapse is possible in a restricted
  class of declarative histories. Start with the actual restrictions
  on the LHS of inductive recursor rules. `SparseFamily.family` only
  covers selector equations and rules valid at every graph cutoff.
  No inference from that subclass to all `VEnvDeclsWF` is justified.
* **Test a fourth inversion obligation.** `Transitions.four_tests`
  classifies four properties of the two-constructor family, including
  rank uniqueness. Rank uniqueness is an auxiliary property, not the
  fourth field of LeanPort's `DefEqInjectivity`. Investigate reverse
  weakening for positive finite motives. Use
  [StrengthClosed](../dependent/StrengthClosed.v) and the actual
  depth-sensitive obligation. `collapse_pi` is a warning that
  cancellation can hold for a degenerate reason. Preserve the exact
  context and depth assumptions in any counterexample.

## Verification and recovery

Use the [extended replay instructions](REPLAY.md). Recheck cgroup RAM,
CPU, disk, checkout status, branches, remote reachability, and
toolchain versions. In this run `/workspace/leanport` was at
`5aaf5789ca978a823f2bca76d8882281b61cdf79`. The two Rocq 9.3.1
shell setups were `/tmp/sid/env` and `/tmp/toolchain-v1/env`.
Verified admission builds were at `/tmp/admission-v1` and
`/tmp/second-admission`. Scratch `/tmp/bridge` contains trial
modules and carries no audit status. Use fresh destinations for evidence.

The [full-port handoff](../../RESUME.md) remains the source for the
separate con-leche and con-agua machine and audit obligations. Maintain
`full_port_complete=false` and `proof_acceptance=false`. The present
research does not replace those checks or revive the paused 195-target
run. Record failed conjectures separately from kernel results.
