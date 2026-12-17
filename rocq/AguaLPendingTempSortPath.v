(** Guarded sort payloads need only be narrow, independently of
    denotation. A genuinely new row is the only key premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingTempHandles AguaLPendingExprKeys
  AguaLPendingExprRows AguaLPendingExprFlow AguaLPendingKeyValues
  AguaLArenaLevelDenotationBounds AguaLPendingTempPrefix AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSortPath.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module R := AguaLPendingExprKeys.
Module H := AguaLPendingTempHandles.
Module E := AguaLPendingExprRows.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.

Definition LowRows m := forall u i x, E.Row m u i x -> H.Low x.
Lemma table graph m : Observed graph m -> E.Sorts m -> LowRows m.
Proof.
  intros Seen Rows u i x At.
  destruct (AguaLPendingKeyValues.decoded _ _ _ Seen (Rows _ _ _ At)) as (nf & a & Val).
  exact (AguaLArenaLevelDenotationBounds.level_denotes_bound _ _ _ _ _ Val).
Qed.
Lemma framed m t :
  StoreReadFrame (constructorSchema CSort) m t -> LowRows m -> LowRows t.
Proof.
  intros Frame Before u i x At. exact (Before _ _ _ (R.framed _ _ _ _ _ Frame At)).
Qed.
Lemma restore m t : Reads m t -> LowRows m -> LowRows t.
Proof. intro Frame. exact (framed _ _ (proj1 Frame CSort)). Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Local Notation Live := LowRows.
Definition Keys := forall owner k outputs args s key replies t,
  site owner (Datatypes.S k) (Call outputs "intern_sort" args) s ->
  evalArgs args s = Ok [key] ->
  invoke P (exec P k) "intern_sort" [key] s = Ok (replies,t) ->
  (exists u i, E.Row (heap t) u i key /\ ~E.Row (heap s) u i key) -> H.Low key.
Hypothesis Sources : Keys.

Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Select Path Args Run Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    destruct (F.cases c CSort) as [Same|Different].
    + subst c. pose proof (I.size CSort _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
      destruct values as [|key [|next tail]];try discriminate Size.
      intros u i x At. destruct (R.intern _ _ _ _ _ Run _ _ _ At) as [Old|Added].
      * exact (Before _ _ _ Old).
      * subst x. destruct (AguaLPendingExprFlow.row_cases (heap s) u i key) as [Earlier|Fresh].
        -- exact (Before _ _ _ Earlier).
        -- exact (Sources _ _ _ _ _ _ _ _ Path Args Run
             (ex_intro _ u (ex_intro _ i (conj At Fresh)))).
    + exact (framed _ _ (F.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Run) Different)
        Before).
  - exact (framed _ _ (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run)
      CSort eq_refl) Before).
Qed.

Theorem path owner n c s :
  ordinary root = true -> Live initial -> site owner n c s ->
  (hidden owner = true /\ silent c = true) \/ (safe c = true /\ Live (heap s)).
Proof.
  exact (AguaLPendingTempPrefix.path root fuel actual initial Live restore live_leaf owner n c s).
Qed.
End Route.
End AguaLPendingTempSortPath.
Print Assumptions AguaLPendingTempSortPath.path.
