(** Transfer the projection table invariant once across infer and use
    it for both worker calls. Expression sites remain obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerGraphEffects AguaLPendingWorkerInterns AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolVisit AguaLPendingWorkerLimbSites AguaLPendingHighVisit
  AguaLPendingLiteralSites AguaLPendingWorkerArithmetic AguaLPendingLocalCalls
  AguaLPendingOperandSites AguaLPendingWorkerLeafEffects AguaLPendingWorkerPoolPayload
  AguaLPendingWorkerPoolAccess AguaLPendingWorkerPoolSlices AguaLPendingPool
  AguaLPendingMissScope AguaLPendingMissLookup AguaLPendingMissRoutes AguaLPendingMissTables AguaLPendingMissEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMissOrdered.
Local Notation P := AguaCheckerSourceProgram.
Module G := AguaLPendingWorkerGraphCode.
Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingWorkerPoolPayload.
Module C := AguaLPendingLocalCalls.
Module I := AguaLPendingWorkerInterns.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

Definition Inputs root fuel args initial base :=
  I.Children root fuel args initial /\ Expressions root fuel args initial base.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingMissScope.route root = None ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Inputs root fuel args m base ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ exists next, Observed next t.
Proof.
  intros Allowed Ordinary Outside Node Entry Bound Seen Good [Child Exprs] Run.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  pose proof (H.scratch _ _ _ _ Node Entry Fits Math) as Scratch.
  pose proof (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry Scratch) as Live.
  pose proof (AguaLPendingWorkerLeafEffects.leaves _ _ _ _
      (I.interns _ _ _ _ Child) (AguaLPendingWorkerPoolSlices.pools _ _ _ _ Live)) as Support.
  split.
  - exact (conj Child (conj Fits (conj Math (misses _ _ _ _ _ _ _ _
      Allowed Ordinary Outside Seen Support Run Good Exprs)))).
  - destruct (growth _ _ _ _ Support graph vs t Ordinary Run Seen) as (next & Final & More).
    split;[|exists next;exact Final].
    exact (tables _ _ _ _ Seen Final More
      (AguaLPendingMissLookup.frame _ _ _ _ _ _ Allowed Run) Good).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ _ _ _ _ eq_refl (proj1 G.roots) eq_refl
    (proj1 E.roots) Initial FirstBounds Seen Good Infer FirstRun) as (First & Mid & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ _ _ _ _ eq_refl (proj2 G.roots) eq_refl
    (proj2 E.roots) Second SecondBounds AtMid Mid Whnf NextRun))).
Qed.
End AguaLPendingMissOrdered.
Print Assumptions
  AguaLPendingMissLookup.found
  AguaLPendingMissTables.preserved
  AguaLPendingMissRoutes.path
  AguaLPendingMissEffects.misses
  AguaLPendingMissOrdered.both.
