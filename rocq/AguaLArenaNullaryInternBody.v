(** Complete original nullary interning body through both real source calls
    and every persistent/scratch branch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode
  AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush AguaLArenaNullaryInternScratch AguaLArenaNullaryInternOutcome.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode
  AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush AguaLArenaNullaryInternScratch AguaLArenaNullaryInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternBody.
Local Opaque U W probe.
Theorem nullary_intern_body A D kind schema (key:A) p fuel findName pushName growth s on persistent scratch r final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray schema)) ->
  lookup p pushName=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\
    NullaryInternOutcome A D kind schema key dd (heap s) on persistent scratch value (heap final).
Proof.
  intros Unique WF Width Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call A D kind schema key p fuel findName (W 0) start persistent signal mid
    Unique eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i); split; [reflexivity|left; exists i; repeat split; assumption || reflexivity].
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (nullary_scratch_body A D kind schema key p fuel findName pushName growth ready true persistent scratch signal after dd
        Unique WF Width eq_refl Rel FindLookup PushLookup Branch) as [value [Signal [Hit|Push]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|right; left; split; [exact Missing|split; [reflexivity|exact Hit]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|right; right; right].
        destruct Push as [Value [Miss Updated]].
        split; [exact Missing|split; [reflexivity|split; [exact Miss|split; assumption]]].
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe schema (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (nullary_push_call_persistent A D kind schema key p fuel pushName growth ready persistent scratch d signal after dd
        Unique WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
      injection Run as Signal Output; subst r final.
      exists (W 0); split; [reflexivity|right; right; left].
      split; [exact Missing|split; [reflexivity|split; [reflexivity|exact Updated]]].
Qed.
Print Assumptions nullary_intern_body.
End AguaLArenaNullaryInternBody.
