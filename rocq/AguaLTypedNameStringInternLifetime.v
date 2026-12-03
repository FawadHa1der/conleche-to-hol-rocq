(** Source-only lifetime bridge used by each actual allocating branch.
    Persistent-offset validity is the exact RSlice.intern premise. Room,
    non-slot post arrays and the resulting stores come from execution. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppend AguaLArenaPoolPrefix AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRelation AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaNameStringSlicesAppend AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaStringCallFrame AguaLArenaStringFreshDenotation AguaLArenaProtectedObservations
 AguaLTypedNameStringInternPush AguaLTypedNameStringInternSlices.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppend AguaLArenaPoolPrefix AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRelation AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaNameStringSlicesAppend AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaStringCallFrame AguaLArenaStringFreshDenotation AguaLArenaProtectedObservations
 AguaLTypedNameStringInternPush AguaLTypedNameStringInternSlices.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternLifetime.
Local Opaque U W.

Theorem string_graph_selected_slice graph m offset length :
 NameStores graph m -> PoolSliceLive m offset length ->
 (scratchFlag m=W 0 -> U offset<1099511627776) ->
 RecordSliceLive m(nameTierWord(nameScratchOpen graph))offset length.
Proof.
 intros Stores Slice Offset;apply record_slice_intern;[exact Slice|exact Offset|].
 intro Selected;pose proof(proj1(proj1 Stores))as Mode.
 change(negb(eqb(scratchFlag m)(W 0))=nameScratchOpen graph)in Mode.
 destruct(nameScratchOpen graph);[discriminate|].
 destruct(eqb(scratchFlag m)(W 0))eqn:Flag;[apply eqb_spec;exact Flag|discriminate].
Qed.

Theorem string_call_lifetime graph p name fuel state t pre offset length hash j d values final :
 NameStores graph(heap state) -> U t<2 ->
 RecordSliceLive(heap state)t offset length -> NameStringSlices(heap state) ->
 nameStringProbe(heap state)t pre offset length=[W 0;W 0;j;d] ->
 lookup p name=Some completeStringPush ->
 invoke p(exec p fuel)name[t;pre;offset;length;hash;j]state=Ok(values,final) ->
 NameStringSlices(heap final).
Proof.
 intros Stores Tier Slice Before Probe Lookup Run.
 destruct(string_store_limits graph(heap state)Stores t Tier)as[Control[Cap Layout]].
 pose proof(string_call_room p name fuel state t pre offset length hash j values final Lookup Run)as Room.
 destruct(string_call_frame p name fuel state t pre offset length hash j d values final
  Tier Layout Probe Lookup Run)as[Bound Outside].
 assert(Counts:forall u,U u<2 -> U(count(constructorSchema CStr)(heap state)u)<=67108864).
 { intros u UT;exact(proj1(proj2(string_store_limits graph(heap state)Stores u UT))). }
 apply(string_non_slot_slices _ (heap final)Outside).
 apply string_append_slices;assumption.
Qed.

Theorem string_push_call_lifetime_stores graph p name fuel state scratch d r final dd :
 NameStores graph(heap state) -> nameScratchOpen graph=scratch ->
 PoolSliceLive(heap state)(locals state 1)(locals state 2) ->
 (scratchFlag(heap state)=W 0 -> U(locals state 1)<1099511627776) ->
 NameStringSlices(heap state) ->
 locals state 3=AguaLArenaNameStringHash.nameStringHash(locals state 0)
  (namePoolBytes(heap state)(locals state 1)(locals state 2)) ->
 nameStringProbe(heap state)(nameTierWord scratch)(locals state 0)(locals state 1)(locals state 2)=
  [W 0;W 0;locals state 7;d] ->
 lookup p name=Some completeStringPush ->
 step p(exec p fuel)(stringPushCall name(nameTierWord scratch))state=Ok(r,final) ->
 r=Normal /\ locals final 6=count(constructorSchema CStr)(heap state)(nameTierWord scratch) /\
 NameStores(stringAfter graph(heap state)scratch(locals state 0)
  (namePoolBytes(heap state)(locals state 1)(locals state 2))dd)(heap final) /\
 NameStringSlices(heap final) /\ ConstructorFrame CStr(heap state)(heap final).
Proof.
 intros Stores Mode Slice Offset Slices Hash Probe Lookup Run.
 pose proof(string_push_call_stores graph p name fuel state scratch d r final dd
  Stores Mode Hash Probe Lookup Run)as[Signal[Index[Post Frame]]].
 assert(Lifetime:NameStringSlices(heap final)).
 { cbn[stringPushCall step evalArgs evalE bind]in Run.
   destruct(invoke p(exec p fuel)name
    [nameTierWord scratch;locals state 0;locals state 1;locals state 2;locals state 3;locals state 7]state)
    as[[values mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
   assert(Selected:RecordSliceLive(heap state)(nameTierWord scratch)(locals state 1)(locals state 2)).
   { rewrite <-Mode;exact(string_graph_selected_slice graph(heap state)(locals state 1)(locals state 2)
      Stores Slice Offset). }
   assert(Tier:U(nameTierWord scratch)<2)by(destruct scratch;reflexivity).
   pose proof(string_call_lifetime graph p name fuel state(nameTierWord scratch)
    (locals state 0)(locals state 1)(locals state 2)(locals state 3)(locals state 7)d values mid
    Stores Tier Selected Slices Probe Lookup Call)as After.
   injection Run as Sig Output;subst final;exact After. }
 split;[exact Signal|split;[exact Index|split;[exact Post|split;assumption]]].
Qed.

End AguaLTypedNameStringInternLifetime.
Print Assumptions AguaLTypedNameStringInternLifetime.string_call_lifetime.
Print Assumptions AguaLTypedNameStringInternLifetime.string_push_call_lifetime_stores.
