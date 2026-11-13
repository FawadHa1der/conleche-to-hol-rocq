(** The real scratch zero interning branch preserves zero denotation through
    existing hits and actual nullary allocation, with the full aligned store. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaZeroPushSemantic AguaLArenaLevelStores AguaLArenaAnonPushCallLevels.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaZeroPushSemantic AguaLArenaLevelStores AguaLArenaAnonPushCallLevels.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonScratchLevels.
Local Opaque U W probe.
Theorem anon_scratch_levels names p fuel findName pushName growth s persistent scratch r final :
  LevelStores names (heap s) -> locals s 0=nullaryHash ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap s) true persistent scratch ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  step p (exec p fuel) (nullaryScratch findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ LevelStores names (heap final).
Proof.
  intros Names Hash Store FindLookup PushLookup Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word NameKind (constructorSchema CAnon) tt p fuel findName (W 1) s
    scratch signal mid ltac:(intro a; destruct a; reflexivity)
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 2147483648) i); split; [reflexivity|exact Names].
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (nullaryPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:storeProbe (constructorSchema CAnon) (heap ready) (W 1) (fun _=>true) true (W 0) nullaryHash=
      [W 0;W 0;locals ready 4;d]).
    { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
    destruct (anon_push_call_levels names p pushName fuel growth ready (W 1) d signal after scratch
      Names ltac:(change (1<2);reflexivity) Scratch Layout1 MissProbe PushLookup Push) as [Signal All].
    subst signal; rewrite nullary_return in Run; injection Run as Signal Output; subst r final.
    exists (add (W 2147483648) (locals after 3)); exact (conj eq_refl All).
Qed.
Print Assumptions anon_scratch_levels.
End AguaLArenaAnonScratchLevels.
