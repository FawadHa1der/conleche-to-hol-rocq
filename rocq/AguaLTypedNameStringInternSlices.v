(** Source-only full RSlice preservation across actual nstr_push, including
    optional slot growth. Exact non-slot arrays are obtained from execution;
    append room is extracted from the checked executable prefix. Neither is
    an input oracle. The incoming live slice and persistent-offset condition
    are genuine source RSlice obligations and remain explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import StringStorage X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaRelation
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaPool
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaNameStringSlicesAppend AguaLArenaStringPushCode
 AguaLArenaStringCallFrame AguaLTypedNameStringQuery AguaLTypedNameStringInternPush.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaRelation
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaPool
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaNameStringSlicesAppend AguaLArenaStringPushCode
 AguaLArenaStringCallFrame AguaLTypedNameStringQuery AguaLTypedNameStringInternPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternSlices.
Local Opaque U W.

Theorem string_store_limits graph m : NameStores graph m -> forall t,U t<2 ->
 bound(add(countAddress(constructorSchema CStr))t)(words m(tier0 1))=true /\
 U(count(constructorSchema CStr)m t)<=67108864 /\ TierLayout(constructorSchema CStr)m t.
Proof.
 intros[_[_[Store _]]]t Tier.
 destruct Store as[[Header Epoch][Mode[P[S[L0 L1]]]]].
 destruct P as[PC[PB PR]],S as[SC[SB SR]].
 split.
 - apply count_address_bound;[apply constructor_schema_wf|exact Tier|exact Header].
 - destruct(tier_small_cases t Tier) as [-> | ->];split.
   + rewrite PC;exact PB.
   + exact L0.
   + rewrite SC;exact SB.
   + exact L1.
Qed.

Theorem string_non_slot_slices m final :
 (forall a,arr a<>36%nat -> words final a=words m a) ->
 NameStringSlices m -> NameStringSlices final.
Proof.
 intros Outside Before.
 assert(Top:poolTop final=poolTop m).
 { unfold poolTop,readWord;rewrite(Outside(tier0 1)ltac:(discriminate));reflexivity. }
 assert(Saved:poolSavedTop final=poolSavedTop m).
 { unfold poolSavedTop,readWord;rewrite(Outside(tier0 62)ltac:(discriminate));reflexivity. }
 assert(Count:forall t,count(constructorSchema CStr)final t=count(constructorSchema CStr)m t).
 { intro t;unfold count,readWord;rewrite(Outside(tier0 1)ltac:(discriminate));reflexivity. }
 assert(Fields:forall t i f,field(constructorSchema CStr)final t i f=
  field(constructorSchema CStr)m t i f).
 { intros t i f;unfold field,readWord;
   rewrite(Outside(tierA(recordArray(constructorSchema CStr))t)ltac:(discriminate));reflexivity. }
 intros t i Tier Inside;rewrite Count in Inside;rewrite !Fields.
 apply(proj2(record_slice_congr m final t _ _ Top Saved));exact(Before t i Tier Inside).
Qed.

Theorem string_non_slot_source_record m final t i parent payload :
 (forall a,arr a<>36%nat -> words final a=words m a) ->
 SourceStringRecord m t i parent payload -> SourceStringRecord final t i parent payload.
Proof.
 intros Outside[[[Parent Bytes]Hash][Slice Valid]].
 assert(Top:poolTop final=poolTop m).
 { unfold poolTop,readWord;rewrite(Outside(tier0 1)ltac:(discriminate));reflexivity. }
 assert(Saved:poolSavedTop final=poolSavedTop m).
 { unfold poolSavedTop,readWord;rewrite(Outside(tier0 62)ltac:(discriminate));reflexivity. }
 assert(Fields:forall f,field(constructorSchema CStr)final t i f=
  field(constructorSchema CStr)m t i f).
 { intro f;unfold field,readWord;
   rewrite(Outside(tierA(recordArray(constructorSchema CStr))t)ltac:(discriminate));reflexivity. }
 split.
 - unfold NameStringConsRecord,NameStringRecord;rewrite !Fields.
   split;[split;[exact Parent|]|exact Hash].
   rewrite(name_pool_bytes_frame m final _ _
    (Outside(tier0 0)ltac:(discriminate))(Outside(Tiered 0 true)ltac:(discriminate)));exact Bytes.
 - split;[|exact Valid].
   rewrite !Fields;apply(proj2(record_slice_congr m final t _ _ Top Saved));exact Slice.
Qed.

Theorem string_call_slices graph p name fuel state t parent offset length payload j d values final :
 NameStores graph(heap state) -> U t<2 ->
 StringQuery(heap state)offset length payload ->
 RecordSliceLive(heap state)t offset length -> NameStringSlices(heap state) ->
 nameStringProbe(heap state)t(encode parent)offset length=[W 0;W 0;j;d] ->
 lookup p name=Some completeStringPush ->
 invoke p(exec p fuel)name[t;encode parent;offset;length;
  AguaLArenaNameStringHash.nameStringHash(encode parent)payload;j]state=Ok(values,final) ->
 NameStringSlices(heap final) /\
 SourceStringRecord(heap final)t(count(constructorSchema CStr)(heap state)t)parent payload.
Proof.
 intros Stores Tier Query Slice Before Probe Lookup Run.
 destruct(string_store_limits graph(heap state)Stores t Tier)as[Control[Cap Layout]].
 pose proof(string_call_room p name fuel state t(encode parent)offset length
  (AguaLArenaNameStringHash.nameStringHash(encode parent)payload)j values final Lookup Run)as Room.
 destruct(string_call_frame p name fuel state t(encode parent)offset length
  (AguaLArenaNameStringHash.nameStringHash(encode parent)payload)j d values final
  Tier Layout Probe Lookup Run)as[Bound Outside].
 assert(Counts:forall u,U u<2 -> U(count(constructorSchema CStr)(heap state)u)<=67108864).
 { intros u UT;exact(proj1(proj2(string_store_limits graph(heap state)Stores u UT))). }
 pose proof(string_query_bytes(heap state)offset length payload Query)as Bytes.
 destruct Query as[Live[Valid Words]].
 split.
 - apply(string_non_slot_slices _ (heap final)Outside).
   apply string_append_slices;assumption.
 - apply(string_non_slot_source_record _ (heap final)t
    (count(constructorSchema CStr)(heap state)t)parent payload Outside).
   apply string_append_source_record;assumption.
Qed.

End AguaLTypedNameStringInternSlices.
Print Assumptions AguaLTypedNameStringInternSlices.string_store_limits.
Print Assumptions AguaLTypedNameStringInternSlices.string_non_slot_slices.
Print Assumptions AguaLTypedNameStringInternSlices.string_call_slices.
