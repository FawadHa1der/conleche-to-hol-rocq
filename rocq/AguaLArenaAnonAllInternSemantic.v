(** The complete actual anonymous-name interning body preserves the same interpreted
    physical graph through all persistent and scratch hit/miss paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaAnonProbeDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllPushSemantic AguaLArenaAnonAllScratchSemantic.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaAnonProbeDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllPushSemantic AguaLArenaAnonAllScratchSemantic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonAllInternSemantic.
Local Opaque U W probe.
Theorem anon_all_intern_body graph p fuel findName pushName growth s on r final :
  NameStores graph (heap s) ->
  nameScratchOpen graph=on ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ AnonStoresPost graph value (heap final).
Proof.
  intros All Mode FindLookup PushLookup Run.
  pose proof All as [Obs [Anon [Str Num]]];pose proof Anon as Store;rewrite Mode in Store.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word NameKind (constructorSchema CAnon) tt p fuel findName (W 0) start
    (anonRows (persistentNames graph)) signal mid ltac:(intro a; destruct a; reflexivity)
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i); split; [reflexivity|].
    change (AnonStoresPost graph (add (W 0) i) (heap s)).
    rewrite <-(nullary_handle_zero (constructorSchema CAnon) i ltac:(split; reflexivity)).
    eapply name_post_hit; [exact All|].
    exact (anon_probe_denotes graph (heap s) (W 0) i j d eq_refl Persistent Layout0 (eq_sym Probe) Found eq_refl).
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (anon_all_scratch_semantic graph p fuel findName pushName growth ready signal after
        All eq_refl Mode FindLookup PushLookup Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe (constructorSchema CAnon) (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (anon_all_push_semantic_persistent graph p fuel pushName growth ready d signal after
        All Mode MissProbe PushLookup Push) as [Signal [Index Post]].
      subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
      injection Run as Signal Output; subst r final.
      exists (W 0); split; [reflexivity|exact Post].
Qed.
Print Assumptions anon_all_intern_body.
End AguaLArenaAnonAllInternSemantic.
