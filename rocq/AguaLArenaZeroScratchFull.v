(** The real scratch zero interning branch preserves zero denotation through
    existing hits and actual nullary allocation, with the full aligned store. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroPushFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroPushFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroScratchFull.
Local Opaque U W probe.
Theorem zero_scratch_full N names graph p fuel findName pushName growth s r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) -> locals s 0=nullaryHash ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) true
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryScratch findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ZeroFullPost N names graph value (heap final).
Proof.
  intros Stores Built Obs Hash Store FindLookup PushLookup Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold nullaryScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word LevelKind (constructorSchema CZero) tt p fuel findName (W 1) s
    (zeroRows (scratchLevels graph)) signal mid ltac:(intro a; destruct a; reflexivity)
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 2147483648) i); split; [reflexivity|].
    change (ZeroFullPost N names graph (add (W 2147483648) i) (heap s)).
    rewrite <-(nullary_handle_one (constructorSchema CZero) i ltac:(split; reflexivity)).
    eapply zero_full_post_hit; [exact Built|exact Stores|].
    exact (zero_probe_denotes N names graph (heap s) (W 1) i j d eq_refl Scratch Layout1 (eq_sym Probe) Found Open).
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (nullaryPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:storeProbe (constructorSchema CZero) (heap ready) (W 1) (fun _=>true) true (W 0) nullaryHash=
      [W 0;W 0;locals ready 4;d]).
    { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
    destruct (zero_push_full_scratch N names graph p fuel pushName growth ready d signal after
      Stores Built Obs Store MissProbe PushLookup Push) as [Signal [Index Post]].
    subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
    injection Run as Signal Output; subst r final.
    exists (W 2147483648); split; [reflexivity|exact Post].
Qed.
Print Assumptions zero_scratch_full.
End AguaLArenaZeroScratchFull.
