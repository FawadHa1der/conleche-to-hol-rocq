(** Actual anonymous-name calls preserve the shared complete name stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameStores AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode
  AguaLArenaAnonCallObservation AguaLArenaAnonCallProtected AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameStores AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode
  AguaLArenaAnonCallObservation AguaLArenaAnonCallProtected AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaAnonCallStores.
Local Opaque U W.
Theorem anon_call_stores_persistent graph p name fuel growth state j d values final dd :
  NameStores graph (heap state) -> nameScratchOpen graph=false ->
  storeProbe (constructorSchema CAnon) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  count (constructorSchema CAnon) (heap state) (W 0)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  NameStores (anonAfter graph false dd) (heap final) /\ ConstructorFrame CAnon (heap state) (heap final).
Proof.
  intros All Mode Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Anon as Rel;rewrite Mode in Rel.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  pose proof (anon_call_protected p name fuel growth state (W 0) j d values final
    (anonRows (persistentNames graph)) eq_refl Persistent Layout0 Probe Lookup Run) as Frame.
  destruct (anon_call_observes_persistent graph p name fuel growth state j d values final dd
    Obs Rel Probe Lookup Run) as [Empty [Values [Locals [After Store]]]].
  split;[exact Empty|];split;[exact Values|];split;[exact Locals|];split;[|exact Frame].
  apply name_stores_anon_after with (m:=heap state);[exact Frame|exact All|exact After|].
  rewrite Mode;exact Store.
Qed.
Print Assumptions anon_call_stores_persistent.
Theorem anon_call_stores_scratch graph p name fuel growth state j d values final dd :
  NameStores graph (heap state) -> nameScratchOpen graph=true ->
  storeProbe (constructorSchema CAnon) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  count (constructorSchema CAnon) (heap state) (W 1)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  NameStores (anonAfter graph true dd) (heap final) /\ ConstructorFrame CAnon (heap state) (heap final).
Proof.
  intros All Mode Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Anon as Rel;rewrite Mode in Rel.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  pose proof (anon_call_protected p name fuel growth state (W 1) j d values final
    (anonRows (scratchNames graph)) eq_refl Scratch Layout1 Probe Lookup Run) as Frame.
  destruct (anon_call_observes_scratch graph p name fuel growth state j d values final dd true
    Obs Rel Probe Lookup Run) as [Empty [Values [Locals [After Store]]]].
  split;[exact Empty|];split;[exact Values|];split;[exact Locals|];split;[|exact Frame].
  apply name_stores_anon_after with (m:=heap state);[exact Frame|exact All|exact After|].
  rewrite Mode;exact Store.
Qed.
Print Assumptions anon_call_stores_scratch.
End AguaLArenaAnonCallStores.
