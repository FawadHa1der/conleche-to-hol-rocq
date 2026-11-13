(** Complete actual anonymous-name allocation, with concrete preservation
    of all name-record and pooled-byte observations. Derived hashes are not
    read by this relation and remain the explicit caller-supplied dd. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaAppend AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaLArenaNullaryCallFootprint AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNameAppendFrames AguaLArenaAnonNameObservation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaAppend AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaLArenaNullaryCallFootprint AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNameAppendFrames AguaLArenaAnonNameObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonCallObservation.
Definition anonAfter graph (scratch:bool) dd := appendNameGraph graph scratch NodeAnon dd
  (decode (makeHandle (constructorSchema CAnon) (if scratch then W 1 else W 0) (W 0))).
Local Opaque U W.
Theorem anon_call_observes_persistent graph p name fuel growth state j d values final dd :
  NameObserved graph (heap state) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) false
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  storeProbe (constructorSchema CAnon) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  count (constructorSchema CAnon) (heap state) (W 0)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  NameObserved (anonAfter graph false dd) (heap final) /\
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap final) false
    (anonRows (persistentNames (anonAfter graph false dd))) (anonRows (scratchNames (anonAfter graph false dd))).
Proof.
  intros Obs Store Probe Lookup Run; pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  destruct (nullary_call_footprint unit word NameKind (constructorSchema CAnon)
    (anonRows (persistentNames graph)) tt p name fuel growth state (W 0) j d values final
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CAnon) eq_refl
    Persistent Layout0 Probe Lookup Run) as [Empty [Values [Memory Room]]].
  destruct (nullary_push_persistent unit word NameKind (constructorSchema CAnon) tt p name fuel growth state
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) j d values final dd
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CAnon) eq_refl Store Probe Lookup Run)
    as [_ [Locals Post]].
  split; [exact Empty|]; split; [exact Values|]; split; [exact Locals|]; split.
  - unfold anonAfter; rewrite <-with_anon_graph_persistent.
    eapply anon_frame_name_observed with (m:=heap state) (t:=W 0) (vs:=[W 0]) (j:=j) (i:=W 0) (q:=W 0) (on:=false);
      [|reflexivity|exact Obs|exact Post].
    rewrite Memory; intros a Slot; reflexivity.
  - exact Post.
Qed.
Print Assumptions anon_call_observes_persistent.
Theorem anon_call_observes_scratch graph p name fuel growth state j d values final dd on :
  NameObserved graph (heap state) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) on
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  storeProbe (constructorSchema CAnon) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  count (constructorSchema CAnon) (heap state) (W 1)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  NameObserved (anonAfter graph true dd) (heap final) /\
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap final) on
    (anonRows (persistentNames (anonAfter graph true dd))) (anonRows (scratchNames (anonAfter graph true dd))).
Proof.
  intros Obs Store Probe Lookup Run; pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  destruct (nullary_call_footprint unit word NameKind (constructorSchema CAnon)
    (anonRows (scratchNames graph)) tt p name fuel growth state (W 1) j d values final
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CAnon) eq_refl
    Scratch Layout1 Probe Lookup Run) as [Empty [Values [Memory Room]]].
  destruct (nullary_push_scratch unit word NameKind (constructorSchema CAnon) tt p name fuel growth state
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) on j d values final dd
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CAnon) eq_refl Store Probe Lookup Run)
    as [_ [Locals Post]].
  split; [exact Empty|]; split; [exact Values|]; split; [exact Locals|]; split.
  - unfold anonAfter; rewrite <-with_anon_graph_scratch.
    eapply anon_frame_name_observed with (m:=heap state) (t:=W 1) (vs:=[W 0]) (j:=j) (i:=W 0) (q:=W 0) (on:=on);
      [|reflexivity|exact Obs|exact Post].
    rewrite Memory; intros a Slot; reflexivity.
  - exact Post.
Qed.
Print Assumptions anon_call_observes_scratch.
End AguaLArenaAnonCallObservation.
