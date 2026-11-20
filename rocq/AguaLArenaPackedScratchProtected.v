(** Complete scratch interning branch through its real find and push calls,
    including the insertion path that may grow and rehash the table. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaPairContracts AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
  AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPackedInternPush AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaPackedPushCallProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey
  AguaLArenaPairContracts AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPackedInternPush AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaPackedPushCallProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedScratchProtected.
Local Opaque U W keyedProbe.
Theorem packed_scratch_protected D kind c p fuel findName pushName sb s on persistent scratch r final :
  recordWidth (constructorSchema c)=W 1 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PairStore D kind (constructorSchema c) (packedFieldLow (constructorSchema c)) (packedFieldHigh (constructorSchema c)) fnvPair (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema c)) 2) -> lookup p pushName=Some (completePackedPush (constructorSchema c)) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame c(heap s)(heap final).
Proof.
  intros Width Hash A B Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call D kind (constructorSchema c) p fuel findName (W 1) s scratch signal mid
    Hash A B FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|apply store_frame_refl].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray (constructorSchema c)) (heap ready) (W 1) (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct(packed_push_call_protected c p pushName fuel ready(W 1)d signal after
      Width ltac:(change(1<2);reflexivity) Layout1 MissProbe PushLookup Push)as[Signal Frame].
    subst signal;rewrite packed_return in Run;injection Run as Signal Output;subst r final.
    exists(add sb(locals after 5));exact(conj eq_refl Frame).
Qed.
Print Assumptions packed_scratch_protected.
End AguaLArenaPackedScratchProtected.
