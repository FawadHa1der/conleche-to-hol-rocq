(** The complete actual zero interning body preserves the same interpreted
    physical graph through all persistent and scratch hit/miss paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroPushFull AguaLArenaZeroScratchFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroPushFull AguaLArenaZeroScratchFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroInternFull.
Local Opaque U W probe.
Theorem zero_intern_full N names graph p fuel findName pushName growth s on r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ZeroFullPost N names graph value (heap final).
Proof.
  intros Stores Built Obs Store FindLookup PushLookup Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word LevelKind (constructorSchema CZero) tt p fuel findName (W 0) start
    (zeroRows (persistentLevels graph)) signal mid ltac:(intro a; destruct a; reflexivity)
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i); split; [reflexivity|].
    change (ZeroFullPost N names graph (add (W 0) i) (heap s)).
    rewrite <-(nullary_handle_zero (constructorSchema CZero) i ltac:(split; reflexivity)).
    eapply zero_full_post_hit; [exact Built|exact Stores|].
    exact (zero_probe_denotes N names graph (heap s) (W 0) i j d eq_refl Persistent Layout0 (eq_sym Probe) Found eq_refl).
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (zero_scratch_full N names graph p fuel findName pushName growth ready signal after
        Stores Built Obs eq_refl Store FindLookup PushLookup Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe (constructorSchema CZero) (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (zero_push_full_persistent N names graph p fuel pushName growth ready d signal after
        Stores Built Obs Store MissProbe PushLookup Push) as [Signal [Index Post]].
      subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
      injection Run as Signal Output; subst r final.
      exists (W 0); split; [reflexivity|exact Post].
Qed.
Print Assumptions zero_intern_full.
End AguaLArenaZeroInternFull.
