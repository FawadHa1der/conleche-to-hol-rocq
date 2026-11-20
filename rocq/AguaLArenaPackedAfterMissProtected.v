(** The actual branch after a persistent miss or a source skip. A persistent
    probe result is needed only on the closed-scratch insertion path. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternPush AguaLArenaPackedInternScratch AguaLArenaPackedInternOutcome AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaPackedPushCallProtected AguaLArenaPackedScratchProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternPush AguaLArenaPackedInternScratch AguaLArenaPackedInternOutcome AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaPackedPushCallProtected AguaLArenaPackedScratchProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedAfterMissProtected.
Local Opaque U W keyedProbe.
Theorem packed_after_miss_protected D kind c p fuel findName pushName pb sb s on persistent scratch r final :
  recordWidth (constructorSchema c)=W 1 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PairStore D kind (constructorSchema c) (packedFieldLow (constructorSchema c)) (packedFieldHigh (constructorSchema c)) fnvPair (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema c)) 2) -> lookup p pushName=Some (completePackedPush (constructorSchema c)) ->
  (on=false -> exists d,keyedProbe (slotArray (constructorSchema c)) (heap s) (W 0)
    (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1))=[W 0;W 0;locals s 6;d]) ->
  step p (exec p fuel) (Seq (Ite packedOpen (packedScratch findName pushName sb) Skip)
    (Seq (packedPushCall pushName (W 0)) (packedReturn pb))) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame c(heap s)(heap final).
Proof.
  intros Width Hash A B Rel FindLookup PushLookup Probe Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  cbn [step] in Run; destruct (evalC packedOpen s) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply packed_open_read with (s:=s); assumption).
  subst opened; destruct on.
  - destruct (step p (exec p fuel) (packedScratch findName pushName sb) s) as [[signal after]|err] eqn:Branch;
      cbn [bind] in Run; [|discriminate].
    destruct(packed_scratch_protected D kind c p fuel findName pushName sb s true persistent scratch signal after
      Width Hash A B Rel FindLookup PushLookup Branch)as[value[Signal Frame]].
    subst signal;injection Run as Signal Output;subst r final;exists value;exact(conj eq_refl Frame).
  - cbn [step bind] in Run.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) s) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    destruct (Probe eq_refl) as [d MissProbe].
    destruct(packed_push_call_protected c p pushName fuel s(W 0)d signal after
      Width ltac:(change(0<2);reflexivity) Layout0 MissProbe PushLookup Push)as[Signal Frame].
    subst signal;rewrite packed_return in Run;injection Run as Signal Output;subst r final.
    exists(add pb(locals after 5));exact(conj eq_refl Frame).
Qed.
Print Assumptions packed_after_miss_protected.
End AguaLArenaPackedAfterMissProtected.
