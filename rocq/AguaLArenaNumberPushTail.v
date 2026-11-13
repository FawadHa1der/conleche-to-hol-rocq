(** Actual optional fingerprint growth preserves the numeric-name store and
    its returned pre-append index through both source branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowSourceFrame AguaLArenaNameNumberRelation AguaLArenaNameNumberGrowth.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowSourceFrame AguaLArenaNameNumberRelation AguaLArenaNameNumberGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushTail.
Local Opaque U W add mul sub.
Theorem number_push_tail p fuel cond s r final on persistent scratch : U (locals s 0)<2 ->
  NameNumberStore (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 5) (growCode 38 Fingerprint)) Skip) (Return [Var 4])) s=Ok (r,final) ->
  r=Returned [locals s 4] /\ NameNumberStore (heap final) on persistent scratch.
Proof.
  intros Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 5) (growCode 38 Fingerprint)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout (constructorSchema CNum) (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 5 (growCode 38 Fingerprint) s signal mid 4 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 5) (growCode 38 Fingerprint)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 5) (constructorSchema CNum) Fingerprint s signal mid
      (lv_injective 5) (constructor_schema_wf CNum) Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (name_number_growth (heap s) (heap mid) on persistent scratch (locals s 0) Tier Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Print Assumptions number_push_tail.
End AguaLArenaNumberPushTail.
