(** Actual optional growth followed by return preserves the appended word
    store and the caller's original result index through either branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaPairContracts AguaLArenaPairFields AguaLArenaPairGrowth AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowthInstances AguaLArenaGrowSourceFrame AguaLArenaColumnStore AguaLArenaColumnPackedPushCode.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaFindRenaming AguaLArenaRelation
  AguaLArenaPairContracts AguaLArenaPairFields AguaLArenaPairGrowth AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowthInstances AguaLArenaGrowSourceFrame AguaLArenaColumnStore AguaLArenaColumnPackedPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedPushTail.
Local Opaque U W add mul sub.
Theorem column_packed_growth_tail p fuel D kind schema cond s r final on persistent scratch : SchemaWF schema -> recordWidth schema=W 1 ->
  U (locals s 0)<2 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 10) (growCode (slotArray schema) ExactPair)) Skip) (Return [Var 4])) s=Ok (r,final) ->
  r=Returned [locals s 4] /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) on persistent scratch.
Proof.
  intros WF Width Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 10) (growCode (slotArray schema) ExactPair)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout schema (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 10 (growCode (slotArray schema) ExactPair) s signal mid 4 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 10) (growCode (slotArray schema) ExactPair)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 10) schema ExactPair s signal mid
      (lv_injective 10) WF Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (packed_growth_store D kind schema (heap s) (heap mid) on persistent scratch (locals s 0)
      WF Tier ltac:(rewrite Width; change (0<1); lia) Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Print Assumptions column_packed_growth_tail.
Theorem column_packed_push_tail p fuel D kind schema col cond s r final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> U (locals s 0)<2 ->
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (columnPackedWrite col)
    (Seq (Ite cond (mapS (lvF 10) (growCode (slotArray schema) ExactPair)) Skip) (Return [Var 4]))) s=Ok (r,final) ->
  r=Returned [locals s 4] /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) on persistent scratch.
Proof.
  intros WF Width Tier C R S Rel Run; unfold columnPackedWrite in Run; cbn [step evalE bind] in Run.
  destruct (bound (locals s 4) (words (heap s) (tierA col (locals s 0)))) eqn:Room;
    cbn [bind] in Run; [|discriminate].
  exact (column_packed_growth_tail p fuel D kind schema cond
    (setHeap s (set64 (heap s) (tierA col (locals s 0)) (locals s 4) (locals s 6))) r final on persistent scratch
    WF Width Tier (column_pair_store D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair
      (heap s) col (locals s 0) (locals s 4) (locals s 6) on persistent scratch C R S
      (packed_access_frame schema ltac:(rewrite Width; change (0<1); lia)) Rel) Run).
Qed.
Print Assumptions column_packed_push_tail.
End AguaLArenaColumnPackedPushTail.
