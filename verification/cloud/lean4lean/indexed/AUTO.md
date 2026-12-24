# Certifying admission before running the public checker

[AutoBatch.from_empty](AutoBatch.v) gives a computable sufficient condition
for a batch of ordinary input declarations. Supply the input list and a
natural number k. If `prepare k [] inputs` returns `Some ds`, then

* `check_declarations (k+2) [] inputs` returns exactly `Accept ds`.
* There is a certified declarative history of length `length inputs`.
  Rebuilding ds gives its environment E, with `corresponds ds E` and
  the project's `sound E` invariant.

The more general `batch` theorem starts after any prefix satisfying
`chunks` and `certified`, including certified generated blocks.
It preserves the old history and adds exactly one action per new input.
No hypothesis asks that the public batch or any individual admission
has already succeeded.

## Which computations are safe to use?

To infer a type, [Expose](Expose.v) sometimes uses the public WHNF
machine to reveal a sort or product behind an abbreviation. The
[existing proof](CONVERT.md) asks for a name filter satisfying
[RunHeadGate](RunHeadGate.v). An unrelated recursor in a prefix makes
the filter which accepts every name fail. Manually choosing a filter
for every successive prefix was unnecessary.

[AutoGate](AutoGate.v) starts with every name and repeats a deletion
step. Keep a name if all declarations of that name pass. Reject recursors
and quotients. A definition, theorem or primitive must have a body
whose relevant constants all survived the previous round. Follow both
sides of applications and lambda bodies. This gate skips binder
annotations and products. The number of selected declarations strictly
decreases on each unsuccessful round, so `length ds` rounds suffice.
The proof allows duplicate names and cycles in this filter calculation.
It makes no assertion of well-formedness or termination for those inputs.

The result is the greatest filter satisfying the gate. For every e,
`covered (maximal ds) e = true` iff **some** filter passes that gate on e.
This implies the passivity needed for the WHNF proof. Semantic passivity
may hold for additional expressions. [AutoInfer.maximal_iff](AutoInfer.v)
shows that every successful derivation using a manual filter can be
reproduced with the computed one, with the same output.

## Checking a batch

[AutoAdmit](AutoAdmit.v) tests fresh ordinary names, primitive and
reserved names, unique level parameters, scope, and inference of the
header followed by exposure of a sort. Theorem headers also require
the [zero test](ZERO.md). Safe definitions, theorems and safe opaques
need a scoped body whose inferred type agrees with the header by the
checker's bounded alpha comparison. Safe input axioms need only the
header checks. Primitive hooks and inductive generation are outside
this batch language.

Application checks use the same alpha test. Soundness follows from
its inclusion in the zero-sweep comparison and from the typing of
successful exposure. This gives a public inference result and a
declarative judgment for readable, well-formed contexts on a certified
prefix. The admission proof then reconstructs the relevant checker
branches and extends the history. The next input uses the new prefix.

[AutoChecks](AutoChecks.v) starts with three definitions requiring hidden
sort and product exposure. It adds two explicit LeanPort input axioms
X and a of types Universe and X respectively, a theorem using a,
an opaque using that theorem and a definition using the opaque.
Preparation at k = 2 succeeds and yields public acceptance at fuel 4.
The input axioms are part of the object language. The Rocq proofs use
no corresponding postulates.

The controls include a repeated name, an unsafe axiom and a genuine beta
conversion from `ExposeChecks.full`. The last batch passes the public
checker at fuel 8 while preparation at k = 6 fails. An automatic
passivity filter cannot supply a missing conversion proof. The five
modules contain 29 named assumption queries.

A next step is to derive sufficient conditions for the public comparison
to agree with a **positive** number of typed sweeps under dependent
binders. Start with the rejected beta example, then retain the eta and
weak-head resource counterexamples in [Open indices](OPENIOTA.md)
and [Head reduction](HEAD.md).

`full_port_complete=false` and `proof_acceptance=false`.
