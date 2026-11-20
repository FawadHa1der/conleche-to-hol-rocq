(** Actual optional fingerprint growth preserves the triple store and
    its returned pre-append index through both source branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowSourceFrame AguaLArenaTripleExprLayout AguaLArenaTripleGrowth AguaLArenaTripleFindCode.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowSourceFrame AguaLArenaTripleExprLayout AguaLArenaTripleGrowth AguaLArenaTripleFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushTail.
Local Opaque U W add mul sub.
Theorem triple_push_tail kind p fuel cond s r final on persistent scratch : U (locals s 0)<2 ->
  TripleStore kind (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 6) (growCode(tripleSlotArray kind) Fingerprint)) Skip) (Return [Var 5])) s=Ok (r,final) ->
  r=Returned [locals s 5] /\ TripleStore kind (heap final) on persistent scratch.
Proof.
  intros Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 6) (growCode(tripleSlotArray kind) Fingerprint)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout (constructorSchema(tripleExprConstructor kind)) (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 6 (growCode(tripleSlotArray kind) Fingerprint) s signal mid 5 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 6) (growCode(tripleSlotArray kind) Fingerprint)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 6) (constructorSchema(tripleExprConstructor kind)) Fingerprint s signal mid
      (lv_injective 6) (constructor_schema_wf(tripleExprConstructor kind)) Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (triple_growth kind (heap s) (heap mid) on persistent scratch (locals s 0) Tier Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Print Assumptions triple_push_tail.
End AguaLArenaTriplePushTail.
