(** Child reads under the same graph extension already used at the
    worker boundary. Use the successful infer prefix to establish the
    whnf input graph. No extension at either result is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerInterns AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolVisit
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerPoolAccess AguaLPendingWorkerPoolSlices
  AguaLPendingWorkerLimbSites AguaLPendingHighVisit AguaLPendingWorkerArithmetic
  AguaLPendingWorkerLeafEffects AguaLPendingLocalCalls AguaLPendingOperandSites
  AguaLPendingWorkerLevelRead AguaLPendingWorkerLevelSites
  AguaLPendingWorkerLevelFlow AguaLPendingWorkerLevelPath AguaLPendingReadbackGrowth
  AguaLPendingGraphState AguaLPendingLqEntry AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOrderedChildren.
Local Notation P := AguaCheckerSourceProgram.
Module G := AguaLPendingWorkerGraphCode.
Module F := AguaLPendingWorkerLevelFlow.
Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingWorkerPoolPayload.
Module C := AguaLPendingLocalCalls.
Local Opaque AguaCheckerSourceProgram exec invoke run W U iwResetMemory.

Definition Inputs root fuel args initial base :=
  F.Inputs root fuel args initial /\
  AguaLPendingWorkerGraphEffects.Misses root fuel args initial base.

Lemma effect root fuel args m base replies t :
  G.ordinary root = true -> E.node root -> E.Entry m ->
  AguaLPendingWorkerLimbSites.Bounds root fuel args m ->
  Inputs root fuel args m base ->
  (exists y, Observed y m) ->
  run P fuel root args m = Ok (replies,t) ->
  C.Effects root fuel args m base /\ exists y, Observed y t.
Proof.
  intros Ordinary Node Entry Bound [Read Memo] Seen Run.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  pose proof (AguaLPendingWorkerPoolSlices.pools _ _ _ _
    (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry
      (H.scratch _ _ _ _ Node Entry Fits Math))) as Allocate.
  pose proof (AguaLPendingWorkerLevelPath.children _ _ _ _ Read Allocate Ordinary Seen) as Child.
  split; [exact (conj Child (conj Fits (conj Math Memo)))|].
  destruct Seen as [y Start].
  pose proof (AguaLPendingWorkerLeafEffects.leaves _ _ _ _
    (AguaLPendingWorkerInterns.interns _ _ _ _ Child) Allocate) as Leaves.
  destruct (AguaLPendingWorkerGraphFlow.growth _ _ _ _ Leaves y replies t Ordinary Run Start)
    as (z & After & _). exists z. exact After.
Qed.

Theorem both m count last j pc v g k s t f base levels later :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  AguaLPendingReadbackGrowth.Extends levels base later (heap s) ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Growth Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [FirstBounds SecondBounds].
  destruct (AguaLPendingReadbackGrowth.observed _ _ _ _
    (AguaLPendingLqEntry.reset_growth _ _ _ _ Growth)) as (names & lists & graph & Observations).
  assert (Seen : exists y, Observed y (iwResetMemory (heap s))).
  { exists (Graphs names later lists graph). exact Observations. }
  destruct Flow as (_ & _ & _ & _ & Run & Normalize & _).
  destruct (effect _ _ _ _ _ _ _ (proj1 G.roots) (proj1 E.roots) Initial FirstBounds
    Infer Seen Run) as [Before Mid].
  exact (conj Before (proj1 (effect _ _ _ _ _ _ _ (proj2 G.roots) (proj2 E.roots)
    Second SecondBounds Whnf Mid Normalize))).
Qed.
End AguaLPendingOrderedChildren.
Print Assumptions
  AguaLPendingWorkerLevelRead.read
  AguaLPendingWorkerLevelSites.checked
  AguaLPendingWorkerLevelPath.children
  AguaLPendingOrderedChildren.both.
