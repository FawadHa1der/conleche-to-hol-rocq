(** Actual numeric push CALL statement, retaining its exact old-count
    return, complete post NameStores and constructor frame. Both physical
    tiers use the accepted checked push/growth execution. The derived word
    dd is a logical table column; it is not the physical FNV fingerprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameGraph AguaLArenaNameFreshView AguaLArenaNameNumberRelation
 AguaLArenaNameStores AguaLArenaNumberFreshDenotation AguaLArenaNumberPushCode
 AguaLArenaPackedInternCode AguaLArenaNumberCallStores AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameGraph AguaLArenaNameFreshView AguaLArenaNameNumberRelation
 AguaLArenaNameStores AguaLArenaNumberFreshDenotation AguaLArenaNumberPushCode
 AguaLArenaPackedInternCode AguaLArenaNumberCallStores AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLTypedNameNumberInternPush.
Local Opaque U W.

Theorem number_push_call_stores graph p name fuel state scratch d r final dd :
 NameStores graph(heap state) -> nameScratchOpen graph=scratch ->
 nameNumberProbe(heap state)(nameTierWord scratch)(locals state 0)(locals state 1)=
  [W 0;W 0;locals state 6;d] ->
 lookup p name=Some completeNumberPush ->
 step p(exec p fuel)(packedPushCall name(nameTierWord scratch))state=Ok(r,final) ->
 r=Normal /\ locals final 5=count(constructorSchema CNum)(heap state)(nameTierWord scratch) /\
 NameStores(numberAfter graph(heap state)scratch(locals state 0)(locals state 1)dd)(heap final) /\
 ConstructorFrame CNum(heap state)(heap final).
Proof.
 intros Stores Mode Probe Lookup;cbn[packedPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name
  [nameTierWord scratch;locals state 0;locals state 1;locals state 6]state)
  as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 assert(Result:values=[count(constructorSchema CNum)(heap state)(nameTierWord scratch)] /\
  locals mid=locals state /\
  NameStores(numberAfter graph(heap state)scratch(locals state 0)(locals state 1)dd)(heap mid) /\
  ConstructorFrame CNum(heap state)(heap mid)).
 { destruct scratch.
   - exact(number_call_stores_scratch graph p name fuel state(locals state 0)(locals state 1)
      (locals state 6)d values mid dd Stores Mode Probe Lookup Call).
   - exact(number_call_stores_persistent graph p name fuel state(locals state 0)(locals state 1)
      (locals state 6)d values mid dd Stores Mode Probe Lookup Call). }
 destruct Result as[Values[Locals[After Frame]]];subst values.
 intro Run;injection Run as Signal Output;subst r final.
 split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.

End AguaLTypedNameNumberInternPush.
Print Assumptions AguaLTypedNameNumberInternPush.number_push_call_stores.
