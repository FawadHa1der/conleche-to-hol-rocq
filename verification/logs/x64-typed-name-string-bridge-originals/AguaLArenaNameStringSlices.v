(** Source-only draft of pinned Pool.SliceOK, ModeOK.slice0 and RSlice.
    Persistent records must point into tier zero in addition to satisfying
    the full live-slice disjunction. Promotion callers must supply that
    offset fact when ModeOK is temporarily unavailable; it is not inferred
    from a count bound or from NameStores. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Scan StringStorage ScanUtf8DecodeEncode
 X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSchemaArrays AguaLArenaPool AguaLArenaPoolPrefix AguaLCoreGrowth
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringMatch AguaLArenaNameStringRecord
 AguaLArenaNamePoolBounded AguaLArenaInitialStorage AguaLArenaInitialLevels
 AguaLArenaProtectedObservations AguaLArenaProtectedPool
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaPool
 AguaLArenaPoolPrefix AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringMatch
 AguaLArenaNameStringRecord AguaLArenaNamePoolBounded AguaLArenaInitialStorage
 AguaLArenaInitialLevels AguaLArenaProtectedObservations AguaLArenaProtectedPool
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameStringSlices.

Definition RecordSliceLive m t offset length : Prop :=
 PoolSliceLive m offset length /\ (t=W 0 -> U offset<1099511627776).
Definition NameStringSlices m : Prop := forall t i,
 U t<2 -> U i<U(count(constructorSchema CStr)m t) ->
 RecordSliceLive m t(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2)).
Definition SourceStringRecord m t i (parent:handle NameKind) payload : Prop :=
 NameStringConsRecord m t i(encode parent,payload) /\
 RecordSliceLive m t(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2)) /\ StringStorage.Valid payload.

Local Opaque word byte U W.
Theorem mode_slice_zero m offset length :
 CoreModeOK m -> PoolSliceLive m offset length ->
 scratchFlag m=W 0 -> U offset<1099511627776.
Proof.
 intros[Nonzero|Top][Bound Lifetime]Flag;[contradiction|].
 pose proof(U_range length);lia.
Qed.

Theorem record_slice_intern m t offset length :
 PoolSliceLive m offset length ->
 (scratchFlag m=W 0 -> U offset<1099511627776) ->
 (t=W 0 -> scratchFlag m=W 0) -> RecordSliceLive m t offset length.
Proof. intros Slice Offset Tier;split;[exact Slice|intro Zero;apply Offset,Tier;exact Zero]. Qed.

Theorem record_slice_mode_intern m t offset length :
 CoreModeOK m -> PoolSliceLive m offset length ->
 (t=W 0 -> scratchFlag m=W 0) -> RecordSliceLive m t offset length.
Proof.
 intros Mode Slice Tier;apply record_slice_intern;[exact Slice| |exact Tier].
 exact(mode_slice_zero m offset length Mode Slice).
Qed.

Theorem record_slice_bound m t offset length : RecordSliceLive m t offset length ->
 U offset+U length<=U(poolTop m).
Proof. intros[[Bound Lifetime]Persistent];exact Bound. Qed.

Theorem record_slice_grew m final t offset length :
 RecordSliceLive m t offset length -> CorePoolGrew m final ->
 RecordSliceLive final t offset length.
Proof.
 intros[Slice Persistent]Growth;split;[exact(slice_grew m final offset length Slice Growth)|exact Persistent].
Qed.

Theorem record_slice_congr m final t offset length :
 poolTop final=poolTop m -> poolSavedTop final=poolSavedTop m ->
 (RecordSliceLive final t offset length <-> RecordSliceLive m t offset length).
Proof. intros Top Saved;unfold RecordSliceLive,PoolSliceLive;rewrite Top,Saved;reflexivity. Qed.

Theorem constructor_record_slice c m final t offset length :
 ConstructorFrame c m final ->
 (RecordSliceLive final t offset length <-> RecordSliceLive m t offset length).
Proof.
 intro Frame;apply record_slice_congr.
 - exact(protected_pool_top c m final Frame).
 - exact(protected_pool_saved c m final Frame).
Qed.

Theorem constructor_name_pool_bytes c m final offset length :
 ConstructorFrame c m final -> namePoolBytes final offset length=namePoolBytes m offset length.
Proof.
 intro Frame;unfold namePoolBytes;apply map_ext;intro i.
 rewrite(protected_pool_read c m final _ Frame);reflexivity.
Qed.

Theorem name_string_slices_bounded m : NameStringSlices m -> NamePoolBounded m.
Proof.
 intros Slices t i Tier Inside.
 exact(record_slice_bound m t _ _(Slices t i Tier Inside)).
Qed.

Theorem empty_name_string_slices m : NameObserved emptyNameGraph m -> NameStringSlices m.
Proof.
 intros[_[Low High]]t i Tier Inside;destruct(tier_small_cases t Tier)as[Zero|One];subst t.
 - pose proof(str_count _ _ _ Low)as Count.
   change(U(count(constructorSchema CStr)m(W 0))=0)in Count.
   rewrite Count in Inside;pose proof(U_range i);lia.
 - pose proof(str_count _ _ _ High)as Count.
   change(U(count(constructorSchema CStr)m(W 1))=0)in Count.
   rewrite Count in Inside;pose proof(U_range i);lia.
Qed.
Theorem initial_name_string_slices m : EmptyArenaStorage m -> NameStringSlices m.
Proof.
 intro Empty;destruct(empty_arena_levels m Empty)as[Names[Levels[Built Observed]]].
 apply empty_name_string_slices;exact(proj1 Names).
Qed.

Theorem other_constructor_name_string_slices c m final :
 c<>CStr -> ConstructorFrame c m final -> NameStringSlices m -> NameStringSlices final.
Proof.
 intros Other Frame Slices t i Tier Inside.
 rewrite(protected_constructor_count c CStr m final t Other Tier Frame)in Inside.
 rewrite !(protected_constructor_field c CStr m final t i _ Other Frame).
 apply(proj2(constructor_record_slice c m final t _ _ Frame));apply Slices;assumption.
Qed.

Theorem string_write_name_string_slices m final :
 StringWriteFrame m final -> CorePoolGrew m final ->
 NameStringSlices m -> NameStringSlices final.
Proof.
 intros Frame Growth Slices t i Tier Inside.
 rewrite(string_constructor_count CStr m final t Tier Frame)in Inside.
 rewrite !(string_constructor_field CStr m final t i _ Frame).
 apply record_slice_grew with(m:=m);[apply Slices;assumption|exact Growth].
Qed.

(** A successful collision-safe physical match against a valid source
    record establishes validity of the actual query bytes. Hash equality
    alone is never used as an equality test. *)
Theorem source_string_record_match m t i parent payload pre offset length :
 SourceStringRecord m t i parent payload ->
 nameStringMatchValue m t i pre offset length
  (nameStringHash pre(namePoolBytes m offset length))=true ->
 encode parent=pre /\ payload=namePoolBytes m offset length /\
 StringStorage.Valid(namePoolBytes m offset length).
Proof.
 intros[Record[Slice Valid]]Match.
 pose proof(proj1(name_string_record_match m t i pre offset length
  (encode parent,payload)Record)Match)as Key.
 injection Key as Parent Bytes;split;[exact Parent|split;[exact Bytes|]].
 rewrite <-Bytes;exact Valid.
Qed.

Theorem source_string_record_utf8 m t i parent payload :
 SourceStringRecord m t i parent payload ->
 Scan.validUTF8(namePoolBytes m(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2)))=true.
Proof.
 intros[[[Prefix Bytes]Hash][Slice Valid]].
 change(namePoolBytes m(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2))=payload)in Bytes.
 rewrite Bytes;apply(proj2(ScanUtf8DecodeEncode.valid_iff payload));exact Valid.
Qed.

End AguaLArenaNameStringSlices.
Print Assumptions AguaLArenaNameStringSlices.mode_slice_zero.
Print Assumptions AguaLArenaNameStringSlices.record_slice_intern.
Print Assumptions AguaLArenaNameStringSlices.record_slice_grew.
Print Assumptions AguaLArenaNameStringSlices.initial_name_string_slices.
Print Assumptions AguaLArenaNameStringSlices.string_write_name_string_slices.
Print Assumptions AguaLArenaNameStringSlices.source_string_record_match.
