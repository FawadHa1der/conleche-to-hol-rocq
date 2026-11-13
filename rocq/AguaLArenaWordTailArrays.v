(** Optional actual word-table growth preserves every non-slot array. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthFrame AguaLArenaWholeGrowthFrame AguaLArenaStoreObservation AguaLArenaColumnStore
  AguaLArenaColumnWordPushCode.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaRelation AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthFrame AguaLArenaWholeGrowthFrame
  AguaLArenaStoreObservation AguaLArenaColumnStore AguaLArenaColumnWordPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordTailArrays.
Local Opaque U W add mul sub.
Theorem word_growth_tail_arrays p fuel schema cond s r final : SchemaWF schema ->
  TierLayout schema (heap s) (locals s 0) ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 4) (growCode (slotArray schema) ExactWord)) Skip)
    (Return [Var 3])) s=Ok (r,final) ->
  forall a,arr a<>slotArray schema -> words (heap final) a=words (heap s) a.
Proof.
  intros WF Layout Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 4) (growCode (slotArray schema) ExactWord)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    change (exec p (Datatypes.S fuel) (mapS (lvF 4) (growCode (slotArray schema) ExactWord)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 4) schema ExactWord s signal mid
      (lv_injective 4) WF Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    intros a Different; apply (growth_words _ _ _ (grow_model_frame (slotArray schema) ExactWord (locals s 0) _ _ Model)).
    intro Eq; apply (f_equal arr) in Eq; cbn [tierA arr] in Eq; contradiction.
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; intros; reflexivity.
Qed.
Print Assumptions word_growth_tail_arrays.
End AguaLArenaWordTailArrays.
