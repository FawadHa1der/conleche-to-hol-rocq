(** Full actual nullary interning has the exact constructor write footprint,
    including persistent and scratch hits and successful fresh-record pushes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode
  AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNullaryInternFind AguaLArenaNullaryPushFrame AguaLArenaNullaryScratchFrame AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaProtectedMemory.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode
  AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNullaryInternFind AguaLArenaNullaryPushFrame AguaLArenaNullaryScratchFrame AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaProtectedMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternFrame.
Local Opaque U W probe.
Theorem nullary_intern_frame A D kind c (key:A) p fuel findName pushName growth s on persistent scratch r final :
  (forall a,a=key) -> recordWidth (constructorSchema c)=W 1 ->
  NullaryStore A D kind (constructorSchema c) (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray (constructorSchema c))) ->
  lookup p pushName=Some (exactNullaryPush (recordArray (constructorSchema c)) (slotArray (constructorSchema c)) (countAddress (constructorSchema c)) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame c (heap s) (heap final).
Proof.
  intros Unique Width Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call A D kind (constructorSchema c) key p fuel findName (W 0) start persistent signal mid
    Unique eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i);split;[reflexivity|apply store_frame_refl].
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (nullary_scratch_frame A D kind c key p fuel findName pushName growth ready true persistent scratch signal after
        Unique Width eq_refl Rel FindLookup PushLookup Branch) as [value [Signal Frame]].
      subst signal;injection Run as Signal Output;subst r final.
      exists value;split;[reflexivity|exact Frame].
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe (constructorSchema c) (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (nullary_push_call_frame A D kind c persistent key p pushName fuel growth ready (W 0) d signal after
        Unique Width ltac:(vm_compute;reflexivity) Persistent Layout0 MissProbe PushLookup Push) as [Signal [Index Frame]].
      subst signal;rewrite nullary_return in Run;rewrite Index,add_zero in Run.
      injection Run as Signal Output;subst r final.
      exists (W 0);split;[reflexivity|exact Frame].
Qed.
Print Assumptions nullary_intern_frame.
End AguaLArenaNullaryInternFrame.
