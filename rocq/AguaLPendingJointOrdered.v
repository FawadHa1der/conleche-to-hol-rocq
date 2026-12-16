(** Both actual worker effects from a single input heap carrying
    graph, projection, sort, name and substitution-cache invariants.
    This theorem is conditional on named parameters at reached
    lv_intern sites. It does not establish those names or validate
    the initial heap. The cache is transferred from infer to whnf. *)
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
  AguaLPendingExprNames AguaLPendingMemoSortRows AguaLPendingKeyScope AguaLPendingJointScope
  AguaLPendingJointPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingJointOrdered.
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
Module J := AguaLPendingJointScope.
Module A := AguaLPendingChildArrayOrdered.
Module PCode := AguaLPendingPersistentCode.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingChildArrayScope.pass root = true -> N.ordinary root = true ->
  AguaLPendingMissScope.route root = None -> R.input root args ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Sorts m -> N.Tables m -> M.Table m ->
  J.M.modifies root = false -> K.Params root fuel args m "lv_intern" ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ Sorts t /\ N.Tables t /\ M.Table t /\ exists next, Observed next t.
Proof.
  intros Allowed Ordinary Pass No Outside Route Node Entry Bound Seen Good Rows Names Cache Stable Params Run.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  pose proof (H.scratch _ _ _ _ Node Entry Fits Math) as Scratch.
  pose proof (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry Scratch) as Live.
  pose proof (AguaLPendingWorkerPoolSlices.pools _ _ _ _ Live) as Allocate.
  assert (Initial : exists y, Observed y m) by (exists graph;exact Seen).
  assert (Active : PCode.active root = true) by
    (unfold G.ordinary in Ordinary;apply andb_true_iff in Ordinary;exact (proj1 Ordinary)).
  assert (Sources : J.Names root fuel args m) by
    (exact (conj (N.names _ _ _ _ Active No Names) Params)).
  pose proof (AguaLPendingJointPath.keys _ _ _ _ Sources Allocate Ordinary Pass Initial Rows Cache)
    as Added.
  pose proof (AguaLPendingJointPath.final _ _ _ _ Sources Allocate Ordinary Pass Initial Rows Cache
    vs t Stable Run) as Final.
  destruct (A.advance _ _ _ _ base _ _ _ Allowed Ordinary Pass Outside Route Node Entry Bound
    Seen Good Rows Added Run) as (Effects & Project & Sort & End).
  exact (conj Effects (conj Project (conj Sort
    (conj (N.tables_preserved _ _ _ _ _ _ Active Run Names) (conj Final End))))).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  N.Tables (iwResetMemory (heap s)) ->
  M.Table (iwResetMemory (heap s)) ->
  K.Params "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) "lv_intern" ->
  K.Params "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) "lv_intern" ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Names Cache Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ base _ _ _ eq_refl (proj1 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj1 E.roots) Initial FirstBounds Seen Good Rows Names Cache eq_refl Infer FirstRun)
    as (First & Mid & SortsAt & NamesAt & CacheAt & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ base _ _ _ eq_refl (proj2 G.roots) eq_refl eq_refl eq_refl
    ltac:(intro E;discriminate E) (proj2 E.roots) Second SecondBounds AtMid Mid SortsAt NamesAt CacheAt eq_refl Whnf NextRun))).
Qed.
End AguaLPendingJointOrdered.
Print Assumptions AguaLPendingJointOrdered.both.
