(** The actual derived-column write and optional complete growth preserve
    every array other than that column and the current slot array. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaWriteRecord AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaStoreObservation AguaLArenaColumnStore AguaLArenaColumnWordPushCode AguaLArenaColumnGrowthFrame.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation AguaLArenaWriteRecord
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaStoreObservation
  AguaLArenaColumnStore AguaLArenaColumnWordPushCode AguaLArenaColumnGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnTailFrames.
Local Opaque U W.
Theorem column_tail_other_arrays p fuel schema col cond s r final :
  SchemaWF schema -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  TierLayout schema (heap s) (locals s 0) ->
  step p (exec p fuel) (Seq (columnWordWrite col)
    (Seq (Ite cond (mapS (lvF 8) (growCode (slotArray schema) ExactWord)) Skip) (Return [Var 3]))) s=Ok (r,final) ->
  forall a,arr a<>col -> arr a<>slotArray schema -> words (heap final) a=words (heap s) a.
Proof.
  intros WF C R S Layout Run a OtherColumn OtherSlots.
  unfold columnWordWrite in Run; cbn [step evalE bind] in Run.
  destruct (bound (locals s 3) (words (heap s) (tierA col (locals s 0)))) eqn:Room;
    cbn [bind] in Run; [|discriminate].
  rewrite (growth_tail_arrays p fuel schema cond
    (setHeap s (set64 (heap s) (tierA col (locals s 0)) (locals s 3) (locals s 5))) r final WF
    (observed_layout schema (heap s) _ (locals s 0)
      (column_observation schema (heap s) col (locals s 0) (locals s 3) (locals s 5) C R S) Layout)
    Run a OtherSlots).
  apply words_set64_other; intro Equal; apply (f_equal arr) in Equal; exact (OtherColumn Equal).
Qed.
Print Assumptions column_tail_other_arrays.
End AguaLArenaColumnTailFrames.
