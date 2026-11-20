(** Actual optional fingerprint growth preserves the universe-list store and
    its returned pre-append index through both source branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaUniverseListPushCode AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap
  AguaLArenaGrowthSource AguaLArenaGrowSourceFrame AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming
  AguaLArenaUniverseListPushCode AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthSource
  AguaLArenaGrowSourceFrame AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushTail.
Local Opaque U W add mul sub.
Theorem universe_list_growth_tail p fuel cond s r final on persistent scratch : U (locals s 0)<2 ->
  UniverseListStore (heap s) on persistent scratch ->
  step p (exec p fuel) (Seq (Ite cond (mapS (lvF 13) (growCode 40 Fingerprint)) Skip) (Return [Var 5])) s=Ok (r,final) ->
  r=Returned [locals s 5] /\ UniverseListStore (heap final) on persistent scratch.
Proof.
  intros Tier Rel Run; cbn [step] in Run.
  destruct (evalC cond s) as [test|err] eqn:Cond; cbn [bind] in Run; [|discriminate].
  destruct test; cbn [step bind] in Run.
  - destruct (step p (exec p fuel) (mapS (lvF 13) (growCode 40 Fingerprint)) s) as [[signal mid]|err] eqn:Growth;
      cbn [bind] in Run; [|discriminate].
    assert (Layout:TierLayout (constructorSchema CLevels) (heap s) (locals s 0)).
    { eapply store_tier_layout; [exact Tier|exact Rel]. }
    pose proof (renamed_gap_frame p fuel 13 (growCode 40 Fingerprint) s signal mid 5 ltac:(lia) Growth) as Index.
    change (exec p (Datatypes.S fuel) (mapS (lvF 13) (growCode 40 Fingerprint)) s=Ok (signal,mid)) in Growth.
    destruct (mapped_grow_complete p (Datatypes.S fuel) (lvF 13) (constructorSchema CLevels) Fingerprint s signal mid
      (lv_injective 13) (constructor_schema_wf CLevels) Layout Growth) as [Signal [Model Frame]]; subst signal.
    cbn [bind step evalArgs evalE] in Run; injection Run as Result State; subst r final.
    split; [now rewrite Index|].
    exact (universe_list_growth (heap s) (heap mid) on persistent scratch (locals s 0) Tier Rel Model).
  - cbn [evalArgs evalE bind] in Run; injection Run as Result State; subst r final; split; [reflexivity|exact Rel].
Qed.
Theorem universe_list_push_tail p fuel cond s r final on persistent scratch:U(locals s 0)<2->
 UniverseListStore(heap s)on persistent scratch->
 step p(exec p fuel)(Seq universeListPushColumn
  (Seq(Ite cond(mapS(lvF 13)(growCode 40 Fingerprint))Skip)(Return[Var 5])))s=Ok(r,final)->
 r=Returned[locals s 5] /\UniverseListStore(heap final)on persistent scratch.
Proof.
 intros Tier Rel Run;unfold universeListPushColumn in Run;cbn[step evalE bind]in Run.
 destruct(bound(locals s 5)(words(heap s)(tierA 58(locals s 0))))eqn:Inside;cbn[bind]in Run;[|discriminate].
 apply(universe_list_growth_tail p fuel cond(setHeap s(set64(heap s)(tierA 58(locals s 0))(locals s 5)(locals s 7)))r final on persistent scratch Tier).
 - apply universe_list_column_store;exact Rel.
 - exact Run.
Qed.
Print Assumptions universe_list_push_tail.
End AguaLArenaUniverseListPushTail.
