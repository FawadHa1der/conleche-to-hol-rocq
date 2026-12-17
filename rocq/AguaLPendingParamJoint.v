(** The real workers need only the initial heap invariants and
    readability of the tag-four level temporaries they actually
    consume. The substitution cache, parameter vectors and visible
    rows are all transferred from infer to whnf. *)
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
  AguaLPendingExprNames AguaLPendingMemoSortRows AguaLPendingKeyScope
  AguaLPendingJointOrdered AguaLPendingParamOrigins
  AguaLPendingParamFlow AguaLPendingJointScope AguaLPendingNameFrame
  AguaLPendingNameHeaders AguaLPendingParamVectors AguaLPendingParamSlpScope
  AguaLPendingParamSlpPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamJoint.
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
Module M := AguaLPendingMemoSortRows.
Module A := AguaLPendingJointOrdered.
Module O := AguaLPendingParamOrigins.
Module D := AguaLPendingParamFlow.
Module V := AguaLPendingParamVectors.
Module S := AguaLPendingParamSlpScope.
Module J := AguaLPendingJointScope.
Module PCode := AguaLPendingPersistentCode.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingChildArrayScope.pass root = true -> N.ordinary root = true ->
  AguaLPendingMissScope.route root = None -> R.input root args ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Sorts m -> V.Table m -> D.Table m -> M.Table m ->
  S.spine root = false -> J.M.modifies root = false -> O.Raw root fuel args m ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ Sorts t /\ V.Table t /\ D.Table t /\ M.Table t /\
  exists next, Observed next t.
Proof.
  intros Allowed Ordinary Pass No Outside Route Node Entry Bound Seen Good Rows Names
    Table Cache Other Stable Raw Run.
  assert (Active : PCode.active root = true) by
    (unfold G.ordinary in Ordinary;apply andb_true_iff in Ordinary;exact (proj1 Ordinary)).
  pose proof (AguaLPendingParamSlpPath.names root fuel args m Active Other Names) as Slp.
  pose proof (V.singleton _ Names) as One.
  pose proof (O.sources root fuel args m Active Raw (N.names root fuel args m Active No One) Slp) as Sources.
  pose proof (D.params root fuel args m Active Sources Ordinary Table) as Params.
  destruct (A.advance root fuel args m base graph vs t Allowed Ordinary Pass No Outside Route Node Entry Bound
    Seen Good Rows One Cache Stable Params Run) as (Effects & Project & Sort & _ & End).
  pose proof (V.preserved _ _ (AguaLPendingNameFrame.call _ _ _ _ _ _ Active Run) Names) as After.
  exact (conj Effects (conj Project (conj Sort
    (conj After (conj (D.final root fuel args m Active Sources vs t Ordinary Run Table) End))))).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  D.Table (iwResetMemory (heap s)) -> M.Table (iwResetMemory (heap s)) ->
  O.Raw "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  O.Raw "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Infer Whnf.
  pose proof (V.tables _ Headers) as Names.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ base _ _ _ eq_refl (proj1 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj1 E.roots) Initial FirstBounds Seen Good Rows Names Table
    Cache eq_refl eq_refl Infer FirstRun)
    as (First & Mid & SortsAt & NamesAt & TableAt & CacheAt & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ base _ _ _ eq_refl (proj2 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj2 E.roots) Second SecondBounds AtMid Mid SortsAt NamesAt TableAt
    CacheAt eq_refl eq_refl Whnf NextRun))).
Qed.
End AguaLPendingParamJoint.
Print Assumptions AguaLPendingParamJoint.both.
