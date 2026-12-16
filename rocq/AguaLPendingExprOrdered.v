(** Both expression comparison sites consume readable levels from the
    sort arena. The first worker transfers this invariant and the
    projection table to the second worker's actual initial memory. *)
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
  AguaLPendingExprFlow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingMissEffects
  AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingExprOrdered.
Local Notation P := AguaCheckerSourceProgram.
Module G := AguaLPendingWorkerGraphCode.
Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingWorkerPoolPayload.
Module C := AguaLPendingLocalCalls.
Module I := AguaLPendingWorkerInterns.
Module F := AguaLPendingExprFlow.
Module R := AguaLPendingExprRoutes.
Local Opaque AguaCheckerSourceProgram W U run exec invoke iwResetMemory.

(** No successful comparison or memo outcome is required. *)
Theorem readable root fuel args m owner k outputs a b s x z :
  G.ordinary root = true -> R.input root args ->
  Leaves root fuel args m -> F.Keys root fuel args m -> F.Live m ->
  Reach root fuel args m owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
  (owner = "proof_irrel_half" \/ owner = "quick_sort") ->
  evalArgs [a;b] s = Ok [x;z] ->
  AguaLPendingWorkerGraphEffects.Readable (heap s) x.
Proof.
  intros Ordinary Entry Support Added Start Path Site Args.
  destruct (F.path _ _ _ _ Support Added _ _ _ _ Ordinary Start Path)
    as [Quiet|[_ [_ Good]]].
  - change (G.hidden "lvl_eq_c" = true) in Quiet.
    rewrite G.compare_visible in Quiet. discriminate.
  - destruct (R.operand _ _ _ _ _ _ _ _ _ _ _ _ Entry Path Site Args)
      as (u & i & Read). exact (Good _ _ _ Read).
Qed.

Lemma expressions root fuel args m base :
  G.ordinary root = true -> R.input root args ->
  Leaves root fuel args m -> F.Keys root fuel args m -> F.Live m ->
  Expressions root fuel args m base.
Proof.
  intros Ordinary Entry Support Added Start owner k outputs a b s x answers after
    Path _ Site Args _ _ _ _ _.
  exact (readable _ _ _ _ _ _ _ _ _ _ _ _ Ordinary Entry Support Added Start Path Site Args).
Qed.

Definition Inputs root fuel args initial :=
  I.Children root fuel args initial /\ F.Keys root fuel args initial.

Lemma advance root fuel args m base graph vs t :
  AguaLPendingPool.allowed root = true -> G.ordinary root = true ->
  AguaLPendingMissScope.route root = None -> R.input root args ->
  E.node root -> E.Entry m -> AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Observed graph m -> Tables m -> Sorts m -> Inputs root fuel args m ->
  run P fuel root args m = Ok (vs,t) ->
  C.Effects root fuel args m base /\ Tables t /\ Sorts t /\ exists next, Observed next t.
Proof.
  intros Allowed Ordinary Outside Route Node Entry Bound Seen Good Rows [Child Added] Run.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  pose proof (H.scratch _ _ _ _ Node Entry Fits Math) as Scratch.
  pose proof (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry Scratch) as Live.
  pose proof (AguaLPendingWorkerLeafEffects.leaves _ _ _ _
      (I.interns _ _ _ _ Child) (AguaLPendingWorkerPoolSlices.pools _ _ _ _ Live)) as Support.
  assert (Start : F.Live m) by (split;[exists graph;exact Seen|exact Rows]).
  split.
  - pose proof (expressions _ _ _ _ base Ordinary Route Support Added Start) as Exprs.
    exact (conj Child (conj Fits (conj Math (misses _ _ _ _ _ _ _ _
      Allowed Ordinary Outside Seen Support Run Good Exprs)))).
  - destruct (growth _ _ _ _ Support graph vs t Ordinary Run Seen) as (next & Final & More).
    split;[exact (tables _ _ _ _ Seen Final More
      (AguaLPendingMissLookup.frame _ _ _ _ _ _ Allowed Run) Good)|].
    split;[|exists next;exact Final].
    exact (proj2 (F.final _ _ _ _ Support Added vs t Ordinary Run Start)).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct Flow as (_ & _ & _ & _ & FirstRun & NextRun & _).
  destruct (advance "infer" _ _ _ base _ _ _ eq_refl (proj1 G.roots) eq_refl
    ltac:(intro E;discriminate E) (proj1 E.roots) Initial FirstBounds Seen Good Rows Infer FirstRun)
    as (First & Mid & SortsAt & h & AtMid).
  exact (conj First (proj1 (advance "whnf" _ _ _ base _ _ _ eq_refl (proj2 G.roots) eq_refl
    ltac:(intro E;discriminate E) (proj2 E.roots) Second SecondBounds AtMid Mid SortsAt Whnf NextRun))).
Qed.
End AguaLPendingExprOrdered.
Print Assumptions AguaLPendingExprOrdered.readable AguaLPendingExprOrdered.both.
