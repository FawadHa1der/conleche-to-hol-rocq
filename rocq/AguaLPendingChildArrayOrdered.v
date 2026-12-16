(** Derive level interner children and expression-backed comparison
    operands together, respecting the actual infer-to-whnf heap order.
    The only site premise left here is readability of genuinely new
    intern_sort keys. No initial array or stack premise is needed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerGraphEffects AguaLPendingWorkerInterns AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolVisit AguaLPendingWorkerLimbSites AguaLPendingHighVisit
  AguaLPendingLiteralSites AguaLPendingWorkerArithmetic AguaLPendingLocalCalls
  AguaLPendingOperandSites AguaLPendingWorkerLeafEffects AguaLPendingWorkerPoolPayload
  AguaLPendingWorkerPoolAccess AguaLPendingWorkerPoolSlices AguaLPendingPool
  AguaLPendingMissScope AguaLPendingMissLookup AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows AguaLPendingExprRoutes
  AguaLPendingExprFlow AguaLPendingExprOrdered AguaLPendingChildScope
  AguaLPendingChildPath AguaLPendingChildOrdered AguaLPendingChildArrayPath
  AguaLPendingChildArrayScope AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildArrayOrdered.
Local Notation P := AguaCheckerSourceProgram.
Module G := AguaLPendingWorkerGraphCode.
Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingWorkerPoolPayload.
Module C := AguaLPendingLocalCalls.
Module I := AguaLPendingWorkerInterns.
Module F := AguaLPendingExprFlow.
Module R := AguaLPendingExprRoutes.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingChildArrayScope.pass root = true ->
  AguaLPendingMissScope.route root = None -> R.input root args ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Sorts m -> F.Keys root fuel args m ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ Sorts t /\ exists next, Observed next t.
Proof.
  intros Allowed Ordinary Pass Outside Route Node Entry Bound Seen Good Rows Added Run.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  pose proof (H.scratch _ _ _ _ Node Entry Fits Math) as Scratch.
  pose proof (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry Scratch) as Live.
  pose proof (AguaLPendingWorkerPoolSlices.pools _ _ _ _ Live) as Allocate.
  assert (Initial : exists y, Observed y m) by (exists graph;exact Seen).
  pose proof (AguaLPendingChildArrayPath.arrays _ _ _ _ Added Allocate Ordinary Pass
    Initial Rows) as Fields.
  exact (AguaLPendingChildOrdered.advance _ _ _ _ _ _ _ _ Allowed Ordinary Outside Route
    Node Entry Bound Seen Good Rows (conj Added Fields) Run).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  F.Keys "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  F.Keys "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ base _ _ _ eq_refl (proj1 G.roots) eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj1 E.roots) Initial FirstBounds Seen Good Rows Infer FirstRun)
    as (First & Mid & SortsAt & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ base _ _ _ eq_refl (proj2 G.roots) eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj2 E.roots) Second SecondBounds AtMid Mid SortsAt Whnf NextRun))).
Qed.
End AguaLPendingChildArrayOrdered.
Print Assumptions AguaLPendingChildArrayOrdered.both.
