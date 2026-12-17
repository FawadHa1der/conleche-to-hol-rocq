(** Independent transport of the physical parameter store at every
    ordinary worker prefix. No name interpretation is required. Adapted
    from AguaLPendingParamFlow. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingTempPrefix AguaLPendingWorkerGraphFlow AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingTempParamBounds AguaLPendingLevelParam AguaLArenaHandle
  AguaLArenaWordInternInvoke AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLArenaHandle AguaLArenaNameLevelInvariant.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempParamPath.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module D := AguaLPendingLevelParam.
Module B := AguaLPendingTempParamBounds.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.

Local Notation Live := B.Store.
Lemma initial_store graph m : Observed graph m -> Live m.
Proof.
  intros [Seen _]. do 3 eexists. exact (proj2 (proj2 (proj2 (proj2
    (invariant_levels _ _ _ Seen))))).
Qed.
Lemma framed m t :
  StoreReadFrame (constructorSchema CParam) m t -> Live m -> Live t.
Proof.
  intros Frame (on & p & q & Before). exists on,p,q.
  exact (AguaLArenaReadFrameStores.read_framed_word_store _ _ _ _ _ _ _ _ _ Frame Before).
Qed.
Lemma restore m t : Reads m t -> Live m -> Live t.
Proof. intro Frame. exact (framed _ _ (proj1 Frame CParam)). Qed.
Lemma insert k key s replies t :
  invoke P (exec P k) "intern_param" [key] s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Run (on & p & q & Before).
  destruct (AguaLArenaWordInternInvoke.word_intern_invoke word LevelKind (constructorSchema CParam)
    P k "intern_param" "param_find" "param_push" (W 268435456) (W 2415919104)
    s key replies t on p q (W 1) (constructor_schema_wf CParam) eq_refl Before
    D.find_code D.push_code D.intern_code Run) as (value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exists on,p,q. exact Before.
  - rewrite Same. exists on,p,q. exact Before.
  - do 3 eexists. exact New.
  - do 3 eexists. exact New.
Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Select Path Args Run Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    destruct (F.cases c CParam) as [Same|Different].
    + subst c. pose proof (I.size CParam _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
      destruct values as [|key [|next tail]];try discriminate Size.
      exact (insert _ _ _ _ _ Run Before).
    + exact (framed _ _ (F.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Run) Different)
        Before).
  - exact (framed _ _ (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run)
      CParam eq_refl) Before).
Qed.

Theorem path owner n c s :
  ordinary root = true -> Live initial -> site owner n c s ->
  (hidden owner = true /\ silent c = true) \/ (safe c = true /\ Live (heap s)).
Proof.
  exact (AguaLPendingTempPrefix.path root fuel actual initial Live restore live_leaf owner n c s).
Qed.

End Route.
End AguaLPendingTempParamPath.
Print Assumptions AguaLPendingTempParamPath.path.

