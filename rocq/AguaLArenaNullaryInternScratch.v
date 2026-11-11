(** Complete actual scratch branch: find an existing node, or call the real
    push and return its scratch handle with the full store relation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode
  AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode
  AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternScratch.
Local Opaque U W probe.
Theorem nullary_scratch_body A D kind schema (key:A) p fuel findName pushName growth s on persistent scratch r final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 -> locals s 0=nullaryHash ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray schema)) ->
  lookup p pushName=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  step p (exec p fuel) (nullaryScratch findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\
    ((exists i,value=add (W 2147483648) i /\
      find (fun _ _=>true) scratch key=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=W 2147483648 /\ find (fun _ _=>true) scratch key=None /\
      NullaryStore A D kind schema (heap final) on persistent
        (push (fun _ _=>true) scratch key dd (decode (makeHandle schema (W 1) (W 0)))))).
Proof.
  intros Unique WF Width Hash Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call A D kind schema key p fuel findName (W 1) s scratch signal mid
    Unique Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 2147483648) i); split; [reflexivity|left; exists i; repeat split; assumption || reflexivity].
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (nullaryPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:storeProbe schema (heap ready) (W 1) (fun _=>true) true (W 0) nullaryHash=
      [W 0;W 0;locals ready 4;d]).
    { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
    destruct (nullary_push_call_scratch A D kind schema key p fuel pushName growth ready persistent scratch on d signal after dd
      Unique WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
    injection Run as Signal Output; subst r final.
    exists (W 2147483648); split; [reflexivity|right; split; [reflexivity|split; [exact Missing|exact Updated]]].
Qed.
Print Assumptions nullary_scratch_body.
End AguaLArenaNullaryInternScratch.
