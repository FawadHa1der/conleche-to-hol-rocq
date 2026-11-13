(** Complete anonymous-name push calls return an actual anonymous-name-denoting handle, with
    the updated nullary store aligned to the preserved physical graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaAnonCallObservation AguaLArenaAnonFreshDenotation AguaLArenaAnonSemanticPost.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaAnonCallObservation AguaLArenaAnonFreshDenotation AguaLArenaAnonSemanticPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonCallDenotation.
Local Opaque U W.
Theorem anon_call_denotes_persistent graph p name fuel growth state j d values final :
  NameObserved graph (heap state) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) false
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  storeProbe (constructorSchema CAnon) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    AnonPost graph (makeHandle (constructorSchema CAnon) (W 0) (W 0)) (heap final).
Proof.
  intros Obs Store Probe Lookup Run.
  destruct (anon_call_observes_persistent graph p name fuel growth state j d values final (W 0) Obs Store Probe Lookup Run)
    as [Empty [Values [Locals [Observed Post]]]].
  split; [exact Values|]; split; [exact Locals|].
  eapply anon_post_append; [exact Observed|exact Post|].
  exact (anon_after_denotes graph (heap state) false (W 0) Obs Empty
    ltac:(discriminate)).
Qed.
Print Assumptions anon_call_denotes_persistent.
Theorem anon_call_denotes_scratch graph p name fuel growth state j d values final :
  NameObserved graph (heap state) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) true
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  storeProbe (constructorSchema CAnon) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    AnonPost graph (makeHandle (constructorSchema CAnon) (W 1) (W 0)) (heap final).
Proof.
  intros Obs Store Probe Lookup Run.
  assert (Open:nameScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (anon_call_observes_scratch graph p name fuel growth state j d values final (W 0) true Obs Store Probe Lookup Run)
    as [Empty [Values [Locals [Observed Post]]]].
  split; [exact Values|]; split; [exact Locals|].
  eapply anon_post_append; [exact Observed|exact Post|].
  exact (anon_after_denotes graph (heap state) true (W 0) Obs Empty
    (fun _=>Open)).
Qed.
Print Assumptions anon_call_denotes_scratch.
End AguaLArenaAnonCallDenotation.
