(** The actual derived-column write and optional complete growth preserve
    every array other than that column and the current slot array. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaWriteRecord AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaStoreObservation AguaLArenaColumnStore AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedGrowthFrame.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation AguaLArenaWriteRecord
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaStoreObservation
  AguaLArenaColumnStore AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedTailFrames.
Local Opaque U W.
Theorem packed_tail_other_arrays p fuel schema col cond s r final :
  SchemaWF schema -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  TierLayout schema (heap s) (locals s 0) ->
  step p (exec p fuel) (Seq (columnPackedWrite col)
    (Seq (Ite cond (mapS (lvF 10) (growCode (slotArray schema) ExactPair)) Skip) (Return [Var 4]))) s=Ok (r,final) ->
  forall a,arr a<>col -> arr a<>slotArray schema -> words (heap final) a=words (heap s) a.
Proof.
  intros WF C R S Layout Run a OtherColumn OtherSlots.
  unfold columnPackedWrite in Run; cbn [step evalE bind] in Run.
  destruct (bound (locals s 4) (words (heap s) (tierA col (locals s 0)))) eqn:Room;
    cbn [bind] in Run; [|discriminate].
  rewrite (packed_growth_tail_arrays p fuel schema cond
    (setHeap s (set64 (heap s) (tierA col (locals s 0)) (locals s 4) (locals s 6))) r final WF
    (observed_layout schema (heap s) _ (locals s 0)
      (column_observation schema (heap s) col (locals s 0) (locals s 4) (locals s 6) C R S) Layout)
    Run a OtherSlots).
  apply words_set64_other; intro Equal; apply (f_equal arr) in Equal; exact (OtherColumn Equal).
Qed.
Print Assumptions packed_tail_other_arrays.
End AguaLArenaPackedTailFrames.
