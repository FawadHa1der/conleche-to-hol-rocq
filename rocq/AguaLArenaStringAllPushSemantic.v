(** The actual intern push statement retains recursive string-name meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStringInternCode AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode
  AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringCallAllDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStringInternCode AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode
  AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringCallAllDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringAllPushSemantic.
Local Opaque U W.
Theorem string_all_push_semantic graph parent p name fuel state j d r final scratch base :
  NameStores graph (heap state) -> NameDenotes graph (locals state 0) parent ->
  nameScratchOpen graph=scratch ->
  locals state 3=nameStringHash (locals state 0) (namePoolBytes (heap state) (locals state 1) (locals state 2)) ->
  locals state 7=j -> base=makeHandle (constructorSchema CStr) (nameTierWord scratch) (W 0) ->
  nameStringProbe (heap state) (nameTierWord scratch) (locals state 0) (locals state 1) (locals state 2)=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  step p (exec p fuel) (stringPushCall name (nameTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ StringStoresPost graph parent (namePoolBytes (heap state) (locals state 1) (locals state 2)) (add base (locals final 6)) (heap final).
Proof.
  intros All Parent Mode Hash J Base Probe Lookup; cbn [stringPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [nameTierWord scratch;locals state 0;locals state 1;locals state 2;locals state 3;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (string_call_all_denotes_scratch graph parent p name fuel state (locals state 0) (locals state 1) (locals state 2) (locals state 3) j d values mid
      All Mode Parent Hash Probe Lookup Call) as [Values [Locals Post]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (StringStoresPost graph parent (namePoolBytes (heap state) (locals state 1) (locals state 2))
      (add base (count (constructorSchema CStr) (heap state) (W 1))) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
  - destruct (string_call_all_denotes_persistent graph parent p name fuel state (locals state 0) (locals state 1) (locals state 2) (locals state 3) j d values mid
      All Mode Parent Hash Probe Lookup Call) as [Values [Locals Post]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (StringStoresPost graph parent (namePoolBytes (heap state) (locals state 1) (locals state 2))
      (add base (count (constructorSchema CStr) (heap state) (W 0))) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
Qed.
Print Assumptions string_all_push_semantic.
End AguaLArenaStringAllPushSemantic.
