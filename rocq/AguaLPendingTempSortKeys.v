(** The width of an existing payload is recovered by induction on its
    prefix. No row validity in a future heap is used to initialize the
    zero-iteration case. Adapted from AguaLPendingTempSortPath. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingTempHandles AguaLPendingExprKeys
  AguaLPendingExprRows AguaLPendingTempPrefix AguaLPendingTempSortPath
  AguaLPendingTempSortOrigins AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSortKeys.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module R := AguaLPendingExprKeys.
Module T := AguaLPendingTempSortPath.
Module O := AguaLPendingTempSortOrigins.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.
Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Source : O.Results root fuel actual initial.
Hypothesis Active : ordinary root = true.

Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  T.LowRows (heap s) -> T.LowRows (heap t).
Proof.
  intros Select Path Args Run Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    destruct (F.cases c CSort) as [Same|Different].
    + subst c. pose proof (I.size CSort _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
      destruct values as [|key [|next tail]];try discriminate Size.
      intros u i x At. destruct (R.intern _ _ _ _ _ Run _ _ _ At) as [Old|Added].
      * exact (Before _ _ _ Old).
      * subst x. destruct (O.origin root fuel actual initial Source _ _ _ _ _ _ Active Path Args)
          as [Bound|(_ & a & j & Row)].
        -- exact Bound.
        -- exact (Before a j key Row).
    + exact (T.framed _ _ (F.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Run) Different) Before).
  - exact (T.framed _ _ (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run)
      CSort eq_refl) Before).
Qed.

Theorem narrow owner k xs es s x :
  T.LowRows initial -> site owner (Datatypes.S k) (Call xs "intern_sort" es) s ->
  evalArgs es s = Ok [x] -> Low x.
Proof.
  intros Start Path Eval.
  destruct (O.origin root fuel actual initial Source _ _ _ _ _ _ Active Path Eval)
    as [Bound|(Who & u & i & Row)];[exact Bound|]. subst owner.
  destruct (AguaLPendingTempPrefix.path root fuel actual initial T.LowRows T.restore live_leaf
    _ _ _ _ Active Start Path) as [[Below _]|[_ Before]].
  - discriminate Below.
  - exact (Before u i x Row).
Qed.
Theorem keys : T.LowRows initial -> T.Keys root fuel actual initial.
Proof.
  intros Start owner k xs es s key replies t Path Eval _ _.
  exact (narrow _ _ _ _ _ _ Start Path Eval).
Qed.
End Route.
End AguaLPendingTempSortKeys.
Print Assumptions AguaLPendingTempSortKeys.narrow AguaLPendingTempSortKeys.keys.
