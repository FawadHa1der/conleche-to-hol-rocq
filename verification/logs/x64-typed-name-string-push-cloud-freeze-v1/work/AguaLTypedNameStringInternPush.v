(** Source-only actual nstr_push call facts. The executable count/record
    guards supply PushRoom, including when the following slot growth runs.
    The full shared NameStores and old-count return use the actual probe.
    Hash here is only the physical pool/FNV fingerprint, never derOfView. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts AguaLArenaFindRenaming
 AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRelation AguaLArenaNameStores AguaLArenaStringFreshDenotation
 AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringInternCode
 AguaLArenaStringCallStores AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts AguaLArenaFindRenaming
 AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRelation AguaLArenaNameStores AguaLArenaStringFreshDenotation
 AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringInternCode
 AguaLArenaStringCallStores AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternPush.
Local Opaque U W.

Theorem string_call_room p name fuel state tier pre offset length hash j values final :
 lookup p name=Some completeStringPush ->
 invoke p(exec p fuel)name[tier;pre;offset;length;hash;j]state=Ok(values,final) ->
 PushRoom(constructorSchema CStr)(heap state)tier.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=completeStringPush)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(stringPushBody(mapS(lvF 7)(growCode 36 Fingerprint)))
  (State(heap state)(localsInit[tier;pre;offset;length;hash;j]))=Ok(r,last))in Body.
 unfold stringPushBody in Body.
 destruct(string_push_prefix p(exec p fuel)_ _ r last Body)
  as[mid[Memory[Tier[Index[Room Tail]]]]].
 exact Room.
Qed.

Theorem string_call_stores graph p name fuel state scratch pre offset length hash j d values final dd :
 NameStores graph(heap state) -> nameScratchOpen graph=scratch ->
 hash=AguaLArenaNameStringHash.nameStringHash pre(namePoolBytes(heap state)offset length) ->
 nameStringProbe(heap state)(nameTierWord scratch)pre offset length=[W 0;W 0;j;d] ->
 lookup p name=Some completeStringPush ->
 invoke p(exec p fuel)name[nameTierWord scratch;pre;offset;length;hash;j]state=Ok(values,final) ->
 values=[count(constructorSchema CStr)(heap state)(nameTierWord scratch)] /\
 locals final=locals state /\
 NameStores(stringAfter graph(heap state)scratch pre(namePoolBytes(heap state)offset length)dd)(heap final) /\
 ConstructorFrame CStr(heap state)(heap final).
Proof.
 intros Stores Mode Hash Probe Lookup Run;destruct scratch.
 - exact(string_call_stores_scratch graph p name fuel state pre offset length hash j d values final dd
    Stores Mode Hash Probe Lookup Run).
 - exact(string_call_stores_persistent graph p name fuel state pre offset length hash j d values final dd
    Stores Mode Hash Probe Lookup Run).
Qed.

Theorem string_push_call_stores graph p name fuel state scratch d r final dd :
 NameStores graph(heap state) -> nameScratchOpen graph=scratch ->
 locals state 3=AguaLArenaNameStringHash.nameStringHash(locals state 0)
  (namePoolBytes(heap state)(locals state 1)(locals state 2)) ->
 nameStringProbe(heap state)(nameTierWord scratch)(locals state 0)(locals state 1)(locals state 2)=
  [W 0;W 0;locals state 7;d] ->
 lookup p name=Some completeStringPush ->
 step p(exec p fuel)(stringPushCall name(nameTierWord scratch))state=Ok(r,final) ->
 r=Normal /\ locals final 6=count(constructorSchema CStr)(heap state)(nameTierWord scratch) /\
 NameStores(stringAfter graph(heap state)scratch(locals state 0)
  (namePoolBytes(heap state)(locals state 1)(locals state 2))dd)(heap final) /\
 ConstructorFrame CStr(heap state)(heap final).
Proof.
 intros Stores Mode Hash Probe Lookup;cbn[stringPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name
  [nameTierWord scratch;locals state 0;locals state 1;locals state 2;locals state 3;locals state 7]state)
  as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(string_call_stores graph p name fuel state scratch(locals state 0)(locals state 1)
  (locals state 2)(locals state 3)(locals state 7)d values mid dd Stores Mode Hash Probe Lookup Call)
  as[Values[Locals[After Frame]]];subst values.
 intro Run;injection Run as Signal Output;subst r final.
 split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.

End AguaLTypedNameStringInternPush.
Print Assumptions AguaLTypedNameStringInternPush.string_call_room.
Print Assumptions AguaLTypedNameStringInternPush.string_call_stores.
Print Assumptions AguaLTypedNameStringInternPush.string_push_call_stores.
