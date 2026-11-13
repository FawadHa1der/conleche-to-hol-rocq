(** Actual optional fingerprint growth preserves the string-name store and
    its returned pre-append index through both source branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowSourceFrame AguaLArenaNameStringRelation AguaLArenaNameStringGrowth.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowSourceFrame AguaLArenaNameStringRelation AguaLArenaNameStringGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushTail.
Local Opaque U W add mul sub.
Theorem string_push_tail p fuel cond s r final on persistent scratch : U (locals s 0)<2 ->
  NameStringStore (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 7) (growCode 36 Fingerprint)) Skip) (Return [Var 6])) s=Ok (r,final) ->
  r=Returned [locals s 6] /\ NameStringStore (heap final) on persistent scratch.
Proof.
  intros Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 7) (growCode 36 Fingerprint)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout (constructorSchema CStr) (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 7 (growCode 36 Fingerprint) s signal mid 6 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 7) (growCode 36 Fingerprint)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 7) (constructorSchema CStr) Fingerprint s signal mid
      (lv_injective 7) (constructor_schema_wf CStr) Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (name_string_growth (heap s) (heap mid) on persistent scratch (locals s 0) Tier Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Print Assumptions string_push_tail.
End AguaLArenaStringPushTail.
