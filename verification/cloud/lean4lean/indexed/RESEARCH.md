# Independent universes and mixed admission streams

The current handoff is [ADVANCE.md](ADVANCE.md). This earlier plan
records the starting point for the shared-rank and application proofs.

Work on `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. Before editing, inspect local
changes and history, fetch the research branch and compare both
directions. Preserve newer work and every existing audit. Keep
`full_port_complete=false` and `proof_acceptance=false`. The
[full-port handoff](../../CONTINUE.md) and the paused 195-target
job are separate. No Pages work is needed.

Read [the new collapse classification](INDEPENDENT.md) and
[the new machine and admission results](EXECUTION.md). The
[preceding plan](NEXT.md) started at `175de80ab`. The generalization
beyond five level expressions, the extra-parameter collapse question,
the mixed history invariant and the inference fragment for identities
are now checked within those stated scopes.

## Recover and verify

Use [REPLAY.md](REPLAY.md) to check all four paired archives,
the earlier series, the pinned LeanPort checkout and the experiments.
Reviewing evidence alone does not run the kernel. Recheck resources
and cached paths. This machine had 17 GiB of visible host RAM,
16 GiB in its cgroup, no swap, five visible CPUs with a four-core
quota and 6.7 GiB free disk before work. Two separate builds fit.

The two Rocq 9.3.1 environments were available via `/tmp/sid/env`
and `/tmp/toolchain-v1/env`. Their respective arity parents were
`/tmp/arity-v1` and `/tmp/arity-reproduction-v1`. The latest paired
trees are under `/workspace/scratch/independent-v1` and
`/workspace/scratch/independent-reproduction-v1`. If present,
check both with `indexed/check.py review` and the pinned LeanPort
source. Use fresh directories for new replays. Keep scratch objects
and finite VM experiments out of the proof manifests.

## Next step for the port

**Extend mixed admission beyond references to single constants.**
The key gap between [PrefixMatchStream](PrefixMatchStream.v)
and a general declaration correspondence is checking the body.
The existing alias wrapper infers a type and submits a reference
to exactly one earlier constant, with that type. Its proof knows
the body is well typed before invoking admission.

1. Start with an application of two earlier constants at arbitrary
   universes. Restrict the operator's instantiated signature to a
   syntactic product. Require that the argument's instantiated
   signature is the domain as read, initially also by a successful
   alpha check. Show the public checker returns the instantiated
   codomain. Extend [PrefixMatchInst](PrefixMatchInst.v) from
   universe substitution to expression substitution at the reader.
2. Derive the corresponding typed application in the reconstructed
   history. Generalize [the alias admission step](PrefixMatchAlias.v)
   to bodies in this fragment. Test a concrete chain in which a
   constructor is specialized through a prior definition. Include
   the control where the argument has the wrong type, and one
   where the syntax matches but a raw declaration is marked unsafe.
3. Separate the sufficient syntactic test from eventual completeness.
   An alpha shortcut can miss identical large types at its fixed
   budget. [TreeCheck.fast_iff](TreeCheck.v) gives an exact example.
   Another target is repeated unfolding with a finite acyclic
   reference history. [PrefixMatchDelta](PrefixMatchDelta.v)
   currently certifies each successful bare-constant unfolding.
4. Revisit negative typing for a crossed call in arbitrary prefixes.
   [CrossRead](CrossRead.v) lifts the positive equality to the
   actual extended history F. Its equivalence using typability alone
   still refers to the empty-prefix small history. The earlier graph
   interpretation of that history does not extend automatically to
   arbitrary prior rules.

## Other unresolved directions

* Decide full injectivity for v(u) = u. The rank-zero restriction
  excludes general program typing. It does not establish cancellation
  for a dependent motive. A positive result needs more than a bound
  on the selector spectrum. A negative result should exhibit the
  failed field of `DefEqInjectivity`.
* Look for two constant-free theories separated by a dependent
  judgment despite matching extension profiles. The current profile
  theorem covers selectors under common additions to the same
  declaration with a fixed assignment of arities. It does not cover
  later declarations that refer to recursor names.
* Lift the application-tree criterion beyond identities. The
  constant and second projection are natural controls. Unlike
  identities they can discard untypable arguments during evaluation.
  Include terms where the discarded argument diverges. Raw execution
  and the typechecker already have unbounded fuel gaps on identities.
* Investigate collapse when the selector rank is itself a function
  of several universes shared with the motive. The two-probe test
  relies on the selector rank being the first parameter itself.
  For an index level such as max(u,w), w is no longer free at
  fixed index zero. First test whether the set of valuations below
  an index bound admits an adequate finite family of maximal probes.
