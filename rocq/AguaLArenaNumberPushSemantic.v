(** The actual intern push statement retains recursive numeric-name meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPackedInternCode AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNumberPushCode
  AguaLArenaNumberSemanticPost AguaLArenaNumberCallDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPackedInternCode AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNumberPushCode
  AguaLArenaNumberSemanticPost AguaLArenaNumberCallDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushSemantic.
Local Opaque U W.
Theorem number_push_semantic graph parent p name fuel state j d r final scratch base :
  NameObserved graph (heap state) -> NameDenotes graph (locals state 0) parent ->
  NameNumberStore (heap state) scratch (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  locals state 6=j -> base=makeHandle (constructorSchema CNum) (nameTierWord scratch) (W 0) ->
  nameNumberProbe (heap state) (nameTierWord scratch) (locals state 0) (locals state 1)=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  step p (exec p fuel) (packedPushCall name (nameTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ NumberPost graph parent (locals state 1) (add base (locals final 5)) (heap final).
Proof.
  intros Obs Parent Store J Base Probe Lookup; cbn [packedPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [nameTierWord scratch;locals state 0;locals state 1;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (number_call_denotes_scratch graph parent p name fuel state (locals state 0) (locals state 1) j d values mid
      Obs Parent Store Probe Lookup Call) as [Values [Locals Post]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (NumberPost graph parent (locals state 1)
      (add base (count (constructorSchema CNum) (heap state) (W 1))) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
  - destruct (number_call_denotes_persistent graph parent p name fuel state (locals state 0) (locals state 1) j d values mid
      Obs Parent Store Probe Lookup Call) as [Values [Locals Post]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (NumberPost graph parent (locals state 1)
      (add base (count (constructorSchema CNum) (heap state) (W 0))) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
Qed.
Print Assumptions number_push_semantic.
End AguaLArenaNumberPushSemantic.
