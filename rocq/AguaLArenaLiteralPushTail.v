(** Actual optional fingerprint growth preserves the shared literal store and
    its returned pre-append index through both source branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowSourceFrame AguaLArenaLiteralRawRelation AguaLArenaLiteralRawGrowth.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowSourceFrame AguaLArenaLiteralRawRelation AguaLArenaLiteralRawGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushTail.
Local Opaque U W add mul sub.
Theorem literal_push_tail p fuel cond s r final on persistent scratch : U (locals s 0)<2 ->
  LiteralRawStore (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 6) (growCode 3 Fingerprint)) Skip) (Return [Var 5])) s=Ok (r,final) ->
  r=Returned [locals s 5] /\ LiteralRawStore (heap final) on persistent scratch.
Proof.
  intros Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 6) (growCode 3 Fingerprint)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout (constructorSchema CLit) (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 6 (growCode 3 Fingerprint) s signal mid 5 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 6) (growCode 3 Fingerprint)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 6) (constructorSchema CLit) Fingerprint s signal mid
      (lv_injective 6) (constructor_schema_wf CLit) Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (literal_raw_growth (heap s) (heap mid) on persistent scratch (locals s 0) Tier Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Print Assumptions literal_push_tail.
End AguaLArenaLiteralPushTail.
