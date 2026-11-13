(** The complete actual zero interning body preserves the same interpreted
    physical graph through all persistent and scratch hit/miss paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaZeroPushSemantic AguaLArenaZeroScratchSemantic AguaLArenaNameStores AguaLArenaZeroPushCallNames AguaLArenaZeroScratchNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroProbeDenotation AguaLArenaZeroSemanticPost AguaLArenaZeroPushSemantic AguaLArenaZeroScratchSemantic AguaLArenaNameStores AguaLArenaZeroPushCallNames AguaLArenaZeroScratchNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroInternNames.
Local Opaque U W probe.
Theorem zero_intern_names names p fuel findName pushName growth s on persistent scratch r final :
  NameStores names (heap s) -> NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ NameStores names (heap final).
Proof.
  intros Names Store FindLookup PushLookup Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word LevelKind (constructorSchema CZero) tt p fuel findName (W 0) start
    persistent signal mid ltac:(intro a; destruct a; reflexivity)
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i); split; [reflexivity|exact Names].
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (zero_scratch_names names p fuel findName pushName growth ready persistent scratch signal after
        Names eq_refl Store FindLookup PushLookup Branch) as [value [Signal All]].
      subst signal; injection Run as Signal Output; subst r final; exists value; exact (conj eq_refl All).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe (constructorSchema CZero) (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (zero_push_call_names names p pushName fuel growth ready (W 0) d signal after persistent
        Names ltac:(change (0<2);reflexivity) Persistent Layout0 MissProbe PushLookup Push) as [Signal All].
      subst signal; rewrite nullary_return in Run; injection Run as Signal Output; subst r final.
      exists (add (W 0) (locals after 3)); exact (conj eq_refl All).
Qed.
Print Assumptions zero_intern_names.
End AguaLArenaZeroInternNames.
