(** Readability of lv_intern parameters is reduced to the initial
    visible parameter rows, slp_go and actual tag-four temporary
    reads. The first worker supplies the second worker's rows. *)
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
  AguaLPendingKeyPath AguaLPendingKeyOrdered AguaLPendingParamOrigins
  AguaLPendingParamFlow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamOrdered.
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
Module A := AguaLPendingKeyOrdered.
Module O := AguaLPendingParamOrigins.
Module D := AguaLPendingParamFlow.
Module PCode := AguaLPendingPersistentCode.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

Definition Inputs root fuel args m :=
  O.Raw root fuel args m /\ K.Params root fuel args m "slp_go" /\
  M.Entries root fuel args m.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingChildArrayScope.pass root = true -> N.ordinary root = true ->
  AguaLPendingMissScope.route root = None -> R.input root args ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Sorts m -> N.Tables m -> D.Table m -> Inputs root fuel args m ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ Sorts t /\ N.Tables t /\ D.Table t /\ exists next, Observed next t.
Proof.
  intros Allowed Ordinary Pass No Outside Route Node Entry Bound Seen Good Rows Names
    Table (Raw & Slp & Cache) Run.
  assert (Active : PCode.active root = true) by
    (unfold G.ordinary in Ordinary;apply andb_true_iff in Ordinary;exact (proj1 Ordinary)).
  pose proof (O.sources _ _ _ _ Active Raw (N.names _ _ _ _ Active No Names) Slp) as Sources.
  pose proof (D.params _ _ _ _ Active Sources Ordinary Table) as Params.
  destruct (A.advance _ _ _ _ base _ _ _ Allowed Ordinary Pass No Outside Route Node Entry Bound
    Seen Good Rows Names (conj Params Cache) Run) as (Effects & Project & Sort & After & End).
  exact (conj Effects (conj Project (conj Sort
    (conj After (conj (D.final _ _ _ _ Active Sources _ _ Ordinary Run Table) End))))).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  N.Tables (iwResetMemory (heap s)) -> D.Table (iwResetMemory (heap s)) ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Names Table Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ base _ _ _ eq_refl (proj1 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj1 E.roots) Initial FirstBounds Seen Good Rows Names Table Infer FirstRun)
    as (First & Mid & SortsAt & NamesAt & TableAt & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ base _ _ _ eq_refl (proj2 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj2 E.roots) Second SecondBounds AtMid Mid SortsAt NamesAt TableAt Whnf NextRun))).
Qed.
End AguaLPendingParamOrdered.
Print Assumptions AguaLPendingParamOrdered.both.
