# Which declarations can the checker observe?

The [ordinary program translation](ATOM.md) maps every atom to one
of two fibres of B. The program body contains variables, annotated
lambdas and applications. Even in an open program, each variable
slot is an assumption with a translated arrow type. For public
execution one lookup suffices.

    find_decl LimitDecl.nameB e = Some LimitGate.indB

No constraint on the length or order of e is needed. Under this
condition [HorizonInfer](HorizonInfer.v) and
[HorizonPublic](HorizonPublic.v) identify `infer`, `check` and
`check_defeq` with the original seven-action run at **every** fuel.
The equalities include exact errors and timeouts. They apply to
malformed source terms too. [HorizonRaw](HorizonRaw.v) handles
raw conversion of terms typed at a common source type.

## Why the lookup is enough

Inspecting the free constants alone would miss possible branches of
the evaluator. [HorizonLazy](HorizonLazy.v) checks the actual delta
path for the relevant rigid pairs with or without the Nat primitives.
[HorizonTag](HorizonTag.v) and [HorizonReverse](HorizonReverse.v)
handle both orders of an atomic mismatch against a product. The
proof keeps the level comparison and its dependence on right depth.
[HorizonCompare](HorizonCompare.v) lifts the result to all tree
annotations. [HorizonPath](HorizonPath.v) even permits the environment
and the budget to change at each successful comparison. See the
[exact path cost and counterexamples](FLIP.md).

For a semantic interpretation one needs more. Assume a history in
the [supported chunks](AfterBase.v) containing `LimitGate.small`
with a successful scan and VEnvDeclsWF. [AfterBase.certify](AfterBase.v)
obtains a certificate. Membership of the block and uniqueness of
names recover the lookup. [AfterWorld](AfterWorld.v) excludes a
definition rule for the family head and recovers separation of the
two fibres. The block need not occur at a particular position.
[AfterAlgebra.free](AfterAlgebra.v) extends the earlier free algebra
of arrows and dependent cells to this setting.

[AfterProgram.principal](AfterProgram.v) recovers the full semantic
type up to conversion from a successful ordinary synthesis. At
universe arity zero [HorizonPublic](HorizonPublic.v) now equates
success with sufficient fuel and respectively typability, typing
at the requested header or equality at some common type. The
dependent cell algebra does not extend the program grammar.
[DLeafEscape](DLeafEscape.v) remains a negative control.

## Batch admission

The entries may be assumptions, definitions with any hint, theorems
or opaque declarations. Each indexed entry chooses its own atom
labels. [BottomRun](BottomRun.v) allows these entries to interleave
with [original bottom programs](BOTTOM.md), which ignore that label
map. The executable requests have no universe parameters. No body
mentions another entry in the batch. Theorems must pass the public
proposition check. Unused assumption bodies impose no condition.

Histories are stored newest first. `execute` calls LeanPort's
`check_declarations` on the reversed requests. Given the lookup
above when at least one indexed entry occurs, execution succeeds
exactly when

* all names are distinct, fresh and outside the reserved list,
* every value synthesizes the declared type up to the indicated
  leaf interpretation,
* fuel reaches the maximum of the individual costs, zero for the
  empty batch.

The result is exactly the proposed installation. There is no
separate assumption of scope. [HorizonAdmit](HorizonAdmit.v) and
[BottomEntry](BottomEntry.v) recover it from successful synthesis.
The cost for an assumption is two. For a value take the maximum of
the checked body cost and the header cost, normally two. A theorem
header costs max(2,R) for an indexed tree or max(2,R+1) for bottom,
where R is the right depth. [AfterRunReserved](AfterRunReserved.v)
and [BottomEntry](BottomEntry.v) check the primitive signature path
for safe definitions too.

For a chunked prefix e that contains the small block if needed,
[BottomRun.checked](BottomRun.v) proves

    realizable e  and  execute f e xs = Accept out
      iff
    out = install e xs  and  certifiable out
      and all names allowed  and  limit xs ≤ f.

[BottomHistory.histories](BottomHistory.v) handles a single bottom
entry over any certified predecessor, even without the chunk premise.
[BottomBatch](BottomBatch.v) and [BottomRun.permutation](BottomRun.v)
give invariance of certification and of public success under
permutation with a valid prefix. A plain-only batch works from the
empty prefix. The results do not establish semantic validity of
an arbitrary prefix merely from executable success.

## Failure order and finite controls

[AfterRunControl](AfterRunControl.v) gives a certifiable identity
definition under the reserved name Nat.add, paired with a slower
theorem. Neither order ever succeeds. At fuel three, trying the
definition first gives TypeMismatch and trying the theorem first
times out. The theorem alone succeeds at four.

Run `node indexed/horizon.mjs --check` and
`node indexed/interleave.mjs --check`. The former visited 4,116
trial transitions including 975 successes, 2,817 duplicate names
and 324 missing references. These small extension histories include
references beyond the independent batch grammar. Manually shadowing
B with a declaration of the wrong arity breaks lookup preservation.
Public insertion at the occupied name fails earlier as a duplicate.

The latter script uses hand-specified per-entry costs. It tested
31,860 readings of 3,540 ordered batches through length three.
Reversal changed 10,580 readings and never changed success versus
failure. The `--emit` controls include the reserved name, wrong
prefix and failure order. These observations are finite. See the
[review and replay commands](REPLAY.md) for the general proofs.
