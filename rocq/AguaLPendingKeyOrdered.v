(** The actual sort-key producers discharge the obligations of
    ChildArrayOrdered. At worker entry the environment supplies name
    and projection tables. The remaining path obligations concern
    parameter names of recursive lv_intern and the substitution cache. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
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
  AguaLPendingChildArrayScope AguaLPendingChildArrayOrdered AguaLPendingPersistentCode
  AguaLPendingExprNames AguaLPendingMemoSortPath AguaLPendingKeyScope
  AguaLPendingKeyPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyOrdered.
Local Notation P := AguaCheckerSourceProgram.
Module G := AguaLPendingWorkerGraphCode.
Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingWorkerPoolPayload.
Module C := AguaLPendingLocalCalls.
Module I := AguaLPendingWorkerInterns.
Module F := AguaLPendingExprFlow.
Module R := AguaLPendingExprRoutes.
Module N := AguaLPendingExprNames.
Module K := AguaLPendingKeyScope.
Module M := AguaLPendingMemoSortPath.
Module A := AguaLPendingChildArrayOrdered.
Module PCode := AguaLPendingPersistentCode.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

Definition Inputs root fuel args m :=
  K.Params root fuel args m "lv_intern" /\ M.Entries root fuel args m.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingChildArrayScope.pass root = true -> N.ordinary root = true ->
  AguaLPendingMissScope.route root = None -> R.input root args ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Sorts m -> N.Tables m -> Inputs root fuel args m ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ Sorts t /\ N.Tables t /\ exists next, Observed next t.
Proof.
  intros Allowed Ordinary Pass No Outside Route Node Entry Bound Seen Good Rows Names [Params Cache] Run.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  pose proof (H.scratch _ _ _ _ Node Entry Fits Math) as Scratch.
  pose proof (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry Scratch) as Live.
  pose proof (AguaLPendingWorkerPoolSlices.pools _ _ _ _ Live) as Allocate.
  assert (Initial : exists y, Observed y m) by (exists graph;exact Seen).
  assert (Active : PCode.active root = true) by
    (unfold G.ordinary in Ordinary;apply andb_true_iff in Ordinary;exact (proj1 Ordinary)).
  assert (Sources : K.Inputs root fuel args m).
  { exact (conj (N.names _ _ _ _ Active No Names)
      (conj Params (M.hits _ _ _ _ Cache))). }
  pose proof (AguaLPendingKeyPath.keys _ _ _ _ Sources Allocate Ordinary Pass Initial Rows) as Added.
  destruct (A.advance _ _ _ _ base _ _ _ Allowed Ordinary Pass Outside Route Node Entry Bound
    Seen Good Rows Added Run) as (Effects & Project & Sort & End).
  exact (conj Effects (conj Project (conj Sort
    (conj (N.tables_preserved _ _ _ _ _ _ Active Run Names) End)))).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  N.Tables (iwResetMemory (heap s)) ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Names Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ base _ _ _ eq_refl (proj1 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj1 E.roots) Initial FirstBounds Seen Good Rows Names Infer FirstRun)
    as (First & Mid & SortsAt & NamesAt & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ base _ _ _ eq_refl (proj2 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj2 E.roots) Second SecondBounds AtMid Mid SortsAt NamesAt Whnf NextRun))).
Qed.
End AguaLPendingKeyOrdered.
Print Assumptions AguaLPendingKeyOrdered.both.
