(** Actual optional growth followed by return preserves the appended word
    store and the caller's original result index through either branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowthInstances AguaLArenaGrowSourceFrame AguaLArenaColumnStore AguaLArenaColumnWordPushCode.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaFindRenaming AguaLArenaRelation
  AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowthInstances AguaLArenaGrowSourceFrame AguaLArenaColumnStore AguaLArenaColumnWordPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushTail.
Local Opaque U W add mul sub.
Theorem column_word_growth_tail p fuel D kind schema cond s r final on persistent scratch : SchemaWF schema -> recordWidth schema=W 1 ->
  U (locals s 0)<2 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 8) (growCode (slotArray schema) ExactWord)) Skip) (Return [Var 3])) s=Ok (r,final) ->
  r=Returned [locals s 3] /\ WordStore D kind schema fnvWord (heap final) on persistent scratch.
Proof.
  intros WF Width Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 8) (growCode (slotArray schema) ExactWord)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout schema (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 8 (growCode (slotArray schema) ExactWord) s signal mid 3 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 8) (growCode (slotArray schema) ExactWord)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 8) schema ExactWord s signal mid
      (lv_injective 8) WF Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (word_growth_store D kind schema (heap s) (heap mid) on persistent scratch (locals s 0) WF Width Tier Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Print Assumptions column_word_growth_tail.
Theorem column_word_push_tail p fuel D kind schema col cond s r final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> U (locals s 0)<2 ->
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (columnWordWrite col)
    (Seq (Ite cond (mapS (lvF 8) (growCode (slotArray schema) ExactWord)) Skip) (Return [Var 3]))) s=Ok (r,final) ->
  r=Returned [locals s 3] /\ WordStore D kind schema fnvWord (heap final) on persistent scratch.
Proof.
  intros WF Width Tier C R S Rel Run; unfold columnWordWrite in Run; cbn [step evalE bind] in Run.
  destruct (bound (locals s 3) (words (heap s) (tierA col (locals s 0)))) eqn:Room;
    cbn [bind] in Run; [|discriminate].
  exact (column_word_growth_tail p fuel D kind schema cond
    (setHeap s (set64 (heap s) (tierA col (locals s 0)) (locals s 3) (locals s 5))) r final on persistent scratch
    WF Width Tier (column_word_store D kind schema fnvWord (heap s) col (locals s 0) (locals s 3) (locals s 5)
      on persistent scratch C R S Rel) Run).
Qed.
Print Assumptions column_word_push_tail.
End AguaLArenaColumnWordPushTail.
