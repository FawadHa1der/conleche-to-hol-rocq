# Continue from composition and the executable program theorem

**Latest continuation** — [RESEARCH.md](RESEARCH.md) follows the
[independent-universe decision procedure](INDEPENDENT.md) and
[executable correspondence](EXECUTION.md). The earlier handoff follows.

Stay on `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. Inspect the checkout and compare
with the fetched branch tip before editing. Preserve newer commits,
the original proof sources and archived audits. Keep
`full_port_complete=false` and `proof_acceptance=false`.
The [full-port handoff](../../CONTINUE.md) is separate. The paused
195-target job and GitHub Pages are outside this research replay.

Read [composition](COMPOSITION.md), [machine correspondence](MACHINE.md)
and [replay](REPLAY.md). The [preceding plan](CONTINUE.md) records the
starting point at `4009b8dc9`. The previous finite experiment about
two rules activating one another is now a theorem for actual
declarative histories. The generated small block and those histories
give different answers to admission and to typing.

## Recovery and evidence

* The two latest [kernel summaries](../../evidence/lean4lean-composition-v1/check.log)
  [agree](../../evidence/lean4lean-composition-reproduction-v1/check.log).
  Each run compiled 73 modules over a separately verified 192-object
  arity tree and recursively checked 265 project libraries, 429 with
  dependencies. The checks include 1,885 named queries. Both builds
  used Rocq 9.3.1 on the same host. Run the six-archive review and
  the independent JavaScript tests in [REPLAY.md](REPLAY.md).
* Verify the pinned LeanPort Git objects and the actual resource
  limits again. This run had 16 GiB cgroup RAM, no swap, five visible
  CPUs with a four-core quota and about 7 GiB free disk. The two
  builds fit concurrently. Toolchains were available via
  `/tmp/sid/env` and `/tmp/toolchain-v1/env`. The paired arity trees
  were at `/tmp/arity-v1` and `/tmp/arity-reproduction-v1`.
* If they survive, review the builds at
  `/workspace/scratch/composition-v1` and
  `/workspace/scratch/composition-reproduction-v1` with
  `indexed/check.py review` and the LeanPort root. The other scratch
  copies are for development only. Use fresh destinations for new
  evidence. The pinned manifests identify the compiler inputs.
  An archive review alone does not execute the kernel.

## Next experiment for the port

Remove the five-expression restriction in [DualChecks](DualChecks.v).
In the generated two-constructor block the open call with constructor
b and written index i is typable precisely when b = i or the level
is identically zero. [DualReader.type_exact](DualReader.v) already
proves the declarative direction for all levels. The executable
answer is open beyond the five inputs.

1. Start with the empty prefix and one parameter. Generate short
   level expressions with nested imax, including aliases of zero
   and expressions that vanish at zero alone. Compare the public
   checker against evaluation at one. Keep separate records of a
   negative decision, a declined call and fuel exhaustion. Track
   the minimum fuel by syntax as well as semantic class.
2. Prove a parametric reduction of the crossed call's `infer` to
   comparison of the two selector applications. Check where the
   proof-irrelevance shortcut infers their type. A raw comparison
   cannot replace the typing premises. See the counterexample in
   [ArrowControl](ArrowControl.v). Aim for an eventual equivalence
   with an explicit sufficient fuel bound before seeking sharpness.
3. Transport successes across fresh prefixes using
   [DualPrefix.bridge](DualPrefix.v). Strengthen the invariant from
   equality of name domains to agreement on signatures, then
   equations, for this block and the three singleton cases in
   [SingletonBridge](SingletonBridge.v). An adapter for arbitrary
   Lean4Lean declaration histories remains necessary for the full port.

## Remaining mathematical questions

* **Injectivity at v(u) = u.** The zero-only spectrum rules out
  universal programming here. [MultiIndex](MultiIndex.v) also rules
  out retyping a constructor at a nonzero opposite index. Neither
  supplies product cancellation. Try to recover the branch data
  from the abstract selector for arbitrary dependent motives, or
  find a symbolic counterexample to cancellation. The proof by
  irrelevance in [LimitDependent.prop_safe](LimitDependent.v) only
  applies to an identically zero motive. The independent Hidden
  counterexample prevents general inference from S(1) alone.
* **Total collapse.** The negative result holds for every finite
  list sharing one parameter in the specified declaration. To test
  the boundary, allow a second parameter in the motive and track
  which indices can be instantiated independently. A candidate
  lower bound must derive a symbolic selector, even if every numeral
  already passes. Check the eventual graph model before inferring
  impossibility. Its current transfer premise uses one parameter.
* **Theory comparison.** The two retained recursors in
  [MultiObservations](MultiObservations.v) preserve the listed tests
  under common additions inside one declaration. Try to separate
  constant-free judgments with dependent motives between two blocks
  with the same profile. The numerical maximum alone cannot
  reconstruct a dependent recursor. The comparison with the shorter
  observer and Promote in [the earlier plan](CONTINUE.md) remains open.
* **Evaluation.** [ArrowMachine.typed_outputs](ArrowMachine.v)
  assumes the identity test. Success of public weak-head reduction
  alone implies no inference guarantee. A useful next theorem for
  admitted environments would certify inference and checked equality
  on a simply typed fragment with arbitrary tree annotations, starting
  from [the exact identity application test](ArrowControl.v).

In particular, keep the tests for a variable slot versus a local
definition, and for the two non-equivalent symbolic levels with the
same eventual behavior in [MultiSort.symbolic_gap](MultiSort.v).
They expose assumptions that disappear in closed numerical examples.
