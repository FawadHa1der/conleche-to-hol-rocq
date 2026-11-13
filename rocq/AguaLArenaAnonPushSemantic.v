(** Actual anonymous-name interning call statements retain their complete semantic post. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaAnonSemanticPost AguaLArenaAnonCallDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaAnonSemanticPost AguaLArenaAnonCallDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonPushSemantic.
Local Opaque U W.
Theorem anon_push_semantic_persistent graph p fuel name growth s d r final :
  NameObserved graph (heap s) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap s) false
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  storeProbe (constructorSchema CAnon) (heap s) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
    AnonPost graph (makeHandle (constructorSchema CAnon) (W 0) (W 0)) (heap final).
Proof.
  intros Obs Store Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (anon_call_denotes_persistent graph p name fuel growth s (locals s 4) d values mid
    Obs Store Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.
Print Assumptions anon_push_semantic_persistent.
Theorem anon_push_semantic_scratch graph p fuel name growth s d r final :
  NameObserved graph (heap s) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap s) true
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  storeProbe (constructorSchema CAnon) (heap s) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
    AnonPost graph (makeHandle (constructorSchema CAnon) (W 1) (W 0)) (heap final).
Proof.
  intros Obs Store Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (anon_call_denotes_scratch graph p name fuel growth s (locals s 4) d values mid
    Obs Store Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.
Print Assumptions anon_push_semantic_scratch.
End AguaLArenaAnonPushSemantic.
