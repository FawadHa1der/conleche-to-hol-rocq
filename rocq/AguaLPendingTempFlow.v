(** Width at each lv_node and lp_substl input by independent induction on
    executed worker prefixes. Only the arguments of intern_succ matter.
    Adapted from AguaLPendingParamFlow. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingTempPrefix AguaLPendingWorkerGraphFlow AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingTempRows AguaLPendingTempHandles AguaLPendingTempReads
  AguaLPendingTempSites AguaLPendingTempRoute AguaLPendingParamOrigins
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempFlow.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module R := AguaLPendingTempRows.
Module H := AguaLPendingTempHandles.
Module T := AguaLPendingTempReads.
Module S := AguaLPendingTempSites.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.

Definition LowRows m := forall u i x, R.Row m u i x -> H.Low x.
Lemma table m : T.Succ m -> LowRows m.
Proof. intros Width u i x (Small & Open & Count & Read). exact (Width _ _ _ Small Open Count Read). Qed.
Lemma all m : LowRows m -> T.Succ m.
Proof. intros Rows u i x A B C D. exact (Rows u i x (conj A (conj B (conj C D)))). Qed.
Lemma framed m t :
  StoreReadFrame (constructorSchema CSucc) m t -> LowRows m -> LowRows t.
Proof.
  intros Frame Before u i x At. exact (Before _ _ _ (R.framed _ _ _ _ _ Frame At)).
Qed.
Lemma restore m t : Reads m t -> LowRows m -> LowRows t.
Proof. intro Frame. exact (framed _ _ (proj1 Frame CSucc)). Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Local Notation Live := LowRows.
Definition Keys := forall owner k outputs args s key,
  site owner (Datatypes.S k) (Call outputs "intern_succ" args) s ->
  evalArgs args s = Ok [key] -> H.Low key.
Hypothesis Sources : Keys.

Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Select Path Args Run Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    destruct (F.cases c CSucc) as [Same|Different].
    + subst c. pose proof (I.size CSucc _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
      destruct values as [|key [|next tail]];try discriminate Size.
      intros u i x At. destruct (R.intern _ _ _ _ _ Run _ _ _ At) as [Old|Added].
      * exact (Before _ _ _ Old).
      * subst x. exact (Sources _ _ _ _ _ _ Path Args).
    + exact (framed _ _ (F.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Run) Different)
        Before).
  - exact (framed _ _ (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run)
      CSucc eq_refl) Before).
Qed.

Theorem path owner n c s :
  ordinary root = true -> Live initial -> site owner n c s ->
  (hidden owner = true /\ silent c = true) \/ (safe c = true /\ Live (heap s)).
Proof.
  exact (AguaLPendingTempPrefix.path root fuel actual initial Live restore live_leaf owner n c s).
Qed.

Theorem width : ordinary root = true -> T.Succ initial ->
  AguaLPendingTempRoute.Width root fuel actual initial.
Proof.
  intros Allowed Start k s Path.
  destruct (path _ _ _ _ Allowed (table _ Start) Path) as [[Below _]|[_ Before]];[discriminate Below|].
  exact (all _ Before).
Qed.
Theorem sub : ordinary root = true -> T.Succ initial ->
  forall k s, site "lv_sub_int" (Datatypes.S k) S.subcall s -> T.Succ (heap s).
Proof.
  intros Allowed Start k s Path.
  destruct (path _ _ _ _ Allowed (table _ Start) Path) as [[Below _]|[_ Before]];[discriminate Below|].
  exact (all _ Before).
Qed.
End Route.
End AguaLPendingTempFlow.
Print Assumptions AguaLPendingTempFlow.width AguaLPendingTempFlow.sub.

