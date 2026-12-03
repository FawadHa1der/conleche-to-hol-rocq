(** Source-only draft: full RSlice preservation for the exact four-field
    string-name append. The new record is reconstructed from actual append
    fields and unchanged pool reads. Capacity/room premises are the existing
    physical append contract; an actual interner must derive them from its
    checked execution before applying this theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import StringStorage X64Words AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendControl
 AguaLArenaAppendOtherCount AguaLArenaAppendFields AguaLArenaAppendRecordRoom
 AguaLArenaProtectedAppend AguaLArenaProtectedObservations AguaLArenaPool
 AguaLArenaPoolPrefix AguaLCoreGrowth AguaLArenaNamePhysical AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringSlices.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaAppend
 AguaLArenaAppendContracts AguaLArenaAppendControl AguaLArenaAppendOtherCount
 AguaLArenaAppendFields AguaLArenaAppendRecordRoom AguaLArenaProtectedAppend
 AguaLArenaProtectedObservations AguaLArenaPool AguaLArenaPoolPrefix AguaLCoreGrowth
 AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNameStringRecord AguaLArenaNameStringSlices.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameStringSlicesAppend.
Local Opaque word byte U W add mul.

Theorem string_append_slices m t pre offset length hash j :
 U t<2 -> PushRoom(constructorSchema CStr)m t ->
 bound(add(countAddress(constructorSchema CStr))t)(words m(tier0 1))=true ->
 (forall u,U u<2 -> U(count(constructorSchema CStr)m u)<=67108864) ->
 RecordSliceLive m t offset length -> NameStringSlices m ->
 NameStringSlices(appendRecord(constructorSchema CStr)m t[pre;offset;length;hash]
  j(count(constructorSchema CStr)m t)hash).
Proof.
 intros Tier Room Control Counts Fresh Slices u i UT Inside.
 set(s:=constructorSchema CStr)in *.
 assert(Small:U(count s m t)<1073741824).
 { pose proof(proj1 Room)as Bound;change(U(count s m t)<67108864)in Bound;lia. }
 pose proof(append_constructor_frame CStr m t[pre;offset;length;hash]
  j(count s m t)hash Tier)as Frame.
 apply(proj2(constructor_record_slice CStr m
  (appendRecord s m t[pre;offset;length;hash]j(count s m t)hash)u _ _ Frame)).
 destruct(Z.eq_dec(U u)(U t))as[Same|Different].
 - apply U_injective in Same;subst u.
   rewrite append_count in Inside by(try apply constructor_schema_wf;assumption).
   rewrite add_unsigned,one_unsigned,Z.mod_small in Inside
    by(unfold wordModulus;pose proof(U_range(count s m t));lia).
   assert(Choice:U i<U(count s m t) \/ i=count s m t).
   { destruct(Z_lt_dec(U i)(U(count s m t)));[auto|right;apply U_injective;lia]. }
   destruct Choice as[Old|New].
   + assert(Fields:forall f,U f<4 ->
      field s(appendRecord s m t[pre;offset;length;hash]j(count s m t)hash)t i f=
      field s m t i f).
     { intros f F;apply append_field_old;try apply constructor_schema_wf;try assumption;
       [lia|reflexivity|right;intro Equal;subst i;lia]. }
     rewrite(Fields(W 1)eq_refl),(Fields(W 2)eq_refl);apply Slices;assumption.
   + subst i;rewrite !append_complete_field
      by(try apply constructor_schema_wf;try exact Room;reflexivity);exact Fresh.
 - assert(Apart:t<>u)by(intro Equal;subst;contradiction).
   rewrite append_count_other in Inside by(try apply constructor_schema_wf;assumption).
   assert(Fields:forall f,U f<4 ->
    field s(appendRecord s m t[pre;offset;length;hash]j(count s m t)hash)u i f=
    field s m u i f).
   { intros f F;apply append_field_old;try apply constructor_schema_wf;try assumption.
     - specialize(Counts u UT);lia.
     - reflexivity.
     - left;congruence. }
   rewrite(Fields(W 1)eq_refl),(Fields(W 2)eq_refl);apply Slices;assumption.
Qed.

(** This is the genuine primitive interner premise from RSlice.intern.
    The offset implication must be proved by the promotion caller when
    its temporarily cleared flag does not satisfy CoreModeOK. *)
Theorem string_append_slices_intern m t pre offset length hash j :
 U t<2 -> PushRoom(constructorSchema CStr)m t ->
 bound(add(countAddress(constructorSchema CStr))t)(words m(tier0 1))=true ->
 (forall u,U u<2 -> U(count(constructorSchema CStr)m u)<=67108864) ->
 PoolSliceLive m offset length ->
 (scratchFlag m=W 0 -> U offset<1099511627776) ->
 (t=W 0 -> scratchFlag m=W 0) -> NameStringSlices m ->
 NameStringSlices(appendRecord(constructorSchema CStr)m t[pre;offset;length;hash]
  j(count(constructorSchema CStr)m t)hash).
Proof.
 intros Tier Room Control Counts Slice Offset Target Before.
 apply string_append_slices;try assumption.
 exact(record_slice_intern m t offset length Slice Offset Target).
Qed.

Theorem string_append_slices_mode m t pre offset length hash j :
 U t<2 -> PushRoom(constructorSchema CStr)m t ->
 bound(add(countAddress(constructorSchema CStr))t)(words m(tier0 1))=true ->
 (forall u,U u<2 -> U(count(constructorSchema CStr)m u)<=67108864) ->
 CoreModeOK m -> PoolSliceLive m offset length ->
 (t=W 0 -> scratchFlag m=W 0) -> NameStringSlices m ->
 NameStringSlices(appendRecord(constructorSchema CStr)m t[pre;offset;length;hash]
  j(count(constructorSchema CStr)m t)hash).
Proof.
 intros Tier Room Control Counts Mode Slice Target Before.
 apply string_append_slices;try assumption.
 exact(record_slice_mode_intern m t offset length Mode Slice Target).
Qed.

Theorem string_append_source_record m t parent payload offset length j :
 U t<2 -> PushRoom(constructorSchema CStr)m t ->
 RecordSliceLive m t offset length -> namePoolBytes m offset length=payload ->
 StringStorage.Valid payload ->
 SourceStringRecord
  (appendRecord(constructorSchema CStr)m t
   [encode parent;offset;length;nameStringHash(encode parent)payload]
   j(count(constructorSchema CStr)m t)(nameStringHash(encode parent)payload))
  t(count(constructorSchema CStr)m t)parent payload.
Proof.
 intros Tier Room Slice Bytes Valid.
 set(s:=constructorSchema CStr)in *.
 set(hash:=nameStringHash(encode parent)payload).
 set(final:=appendRecord s m t[encode parent;offset;length;hash]j(count s m t)hash).
 assert(Frame:ConstructorFrame CStr m final).
 { unfold final;apply append_constructor_frame;exact Tier. }
 assert(F0:field s final t(count s m t)(W 0)=encode parent).
 { unfold final;rewrite append_complete_field
    by(try apply constructor_schema_wf;try exact Room;reflexivity);reflexivity. }
 assert(F1:field s final t(count s m t)(W 1)=offset).
 { unfold final;rewrite append_complete_field
    by(try apply constructor_schema_wf;try exact Room;reflexivity);reflexivity. }
 assert(F2:field s final t(count s m t)(W 2)=length).
 { unfold final;rewrite append_complete_field
    by(try apply constructor_schema_wf;try exact Room;reflexivity);reflexivity. }
 assert(F3:field s final t(count s m t)(W 3)=hash).
 { unfold final;rewrite append_complete_field
    by(try apply constructor_schema_wf;try exact Room;reflexivity);reflexivity. }
 change(SourceStringRecord final t(count s m t)parent payload).
 split.
 - unfold NameStringConsRecord;split.
   + unfold NameStringRecord;cbn[fst snd];split;[exact F0|].
     change(namePoolBytes final(field s final t(count s m t)(W 1))
      (field s final t(count s m t)(W 2))=payload).
     rewrite F1,F2,(constructor_name_pool_bytes CStr m final offset length Frame);exact Bytes.
   + exact F3.
 - split;[|exact Valid].
   change(RecordSliceLive final t(field s final t(count s m t)(W 1))
    (field s final t(count s m t)(W 2))).
   rewrite F1,F2;apply(proj2(constructor_record_slice CStr m final t offset length Frame));exact Slice.
Qed.

End AguaLArenaNameStringSlicesAppend.
Print Assumptions AguaLArenaNameStringSlicesAppend.string_append_slices.
Print Assumptions AguaLArenaNameStringSlicesAppend.string_append_slices_intern.
Print Assumptions AguaLArenaNameStringSlicesAppend.string_append_slices_mode.
Print Assumptions AguaLArenaNameStringSlicesAppend.string_append_source_record.
