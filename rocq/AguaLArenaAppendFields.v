(** Existing records survive appending and the new record has its supplied fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaWriteRecordFrame
  AguaLArenaWriteRecordValue AguaLArenaAppend AguaLArenaAppendReads.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaWriteRecordFrame
  AguaLArenaWriteRecordValue AguaLArenaAppend AguaLArenaAppendReads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendFields.
Local Opaque U W add mul.
Theorem append_field_old s m t u vs j c q i f : SchemaWF s -> U t<2 -> U u<2 ->
  U c<1073741824 -> U i<1073741824 -> U f<U (recordWidth s) ->
  Z.of_nat (List.length vs)<=U (recordWidth s) -> (u<>t \/ i<>c) ->
  field s (appendRecord s m t vs j c q) u i f=field s m u i f.
Proof.
  intros WF T V C I F Fit Other; destruct (Z.eq_dec (U u) (U t)) as [Same|Different].
  - apply U_injective in Same; subst u.
    unfold field,readWord; rewrite append_record_array by exact WF.
    change (field s (writeRecord s t c m (W 0) vs) t i f=field s m t i f).
    apply write_record_field_frame; try assumption; try (rewrite zero_unsigned; lia); tauto.
  - unfold field,readWord; rewrite append_array_frame; try reflexivity.
    + intro Same; apply tier_array_injective in Same; try assumption; subst u; contradiction.
    + apply schema_records_slots; exact WF.
    + apply schema_records_control; exact WF.
Qed.
Theorem append_field_new s m t vs j c q f : SchemaWF s -> U c<1073741824 ->
  U f<U (recordWidth s) -> Z.of_nat (List.length vs)=U (recordWidth s) ->
  bound (address s c f) (words m (tierA (recordArray s) t))=true ->
  field s (appendRecord s m t vs j c q) t c f=getD (W 0) vs (U f).
Proof.
  intros WF C F Length Inside; unfold field,readWord; rewrite append_record_array by exact WF.
  change (field s (writeRecord s t c m (W 0) vs) t c f=getD (W 0) vs (U f)).
  rewrite write_record_field_value; try assumption; rewrite zero_unsigned;
    try (rewrite Z.sub_0_r; reflexivity); pose proof (U_range f); lia.
Qed.
Print Assumptions append_field_new.
End AguaLArenaAppendFields.
