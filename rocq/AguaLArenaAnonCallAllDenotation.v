(** Complete anonymous-name push calls return an actual anonymous-name-denoting handle, with
    the updated nullary store aligned to the preserved physical graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaAnonCallObservation AguaLArenaAnonFreshDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonCallStores.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaAnonCallObservation AguaLArenaAnonFreshDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonCallStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonCallAllDenotation.
Local Opaque U W.
Theorem anon_call_all_denotes_persistent graph p name fuel growth state j d values final :
  NameStores graph (heap state) ->
  nameScratchOpen graph=false ->
  storeProbe (constructorSchema CAnon) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    AnonStoresPost graph (makeHandle (constructorSchema CAnon) (W 0) (W 0)) (heap final).
Proof.
  intros All Mode Probe Lookup Run.
  destruct (anon_call_stores_persistent graph p name fuel growth state j d values final (W 0) All Mode Probe Lookup Run)
    as [Empty [Values [Locals [Stores Frame]]]].
  split;[exact Values|];split;[exact Locals|].
  eapply name_post_append;[exact Stores|].
  exact (anon_after_denotes graph (heap state) false (W 0) (proj1 All) Empty
    ltac:(discriminate)).
Qed.
Print Assumptions anon_call_all_denotes_persistent.
Theorem anon_call_all_denotes_scratch graph p name fuel growth state j d values final :
  NameStores graph (heap state) ->
  nameScratchOpen graph=true ->
  storeProbe (constructorSchema CAnon) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    AnonStoresPost graph (makeHandle (constructorSchema CAnon) (W 1) (W 0)) (heap final).
Proof.
  intros All Mode Probe Lookup Run.
  destruct (anon_call_stores_scratch graph p name fuel growth state j d values final (W 0) All Mode Probe Lookup Run)
    as [Empty [Values [Locals [Stores Frame]]]].
  split;[exact Values|];split;[exact Locals|].
  eapply name_post_append;[exact Stores|].
  exact (anon_after_denotes graph (heap state) true (W 0) (proj1 All) Empty
    (fun _=>Mode)).
Qed.
Print Assumptions anon_call_all_denotes_scratch.
End AguaLArenaAnonCallAllDenotation.
