(** Exact non-slot append footprints preserve other name records and the
    actual pool bytes. The string interpretation is the concrete readback. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads AguaLArenaConstructorSeparation
  AguaLArenaConstructorAppendFrame AguaLArenaColumnOtherObservations AguaLArenaNamePoolBytes AguaLArenaNamePhysical.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaAppend AguaLArenaAppendReads AguaLArenaConstructorSeparation AguaLArenaConstructorAppendFrame
  AguaLArenaColumnOtherObservations AguaLArenaNamePoolBytes AguaLArenaNamePhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameAppendFrames.
Definition ArrayAppendObservation c m mf t vs j i q := forall a,arr a<>slotArray (constructorSchema c) ->
  words mf a=words (appendRecord (constructorSchema c) m t vs j i q) a.
Lemma constructor_pool_separate c : recordArray (constructorSchema c)<>0%nat /\ slotArray (constructorSchema c)<>0%nat.
Proof. destruct c; split; discriminate. Qed.
Local Opaque U W.
Theorem array_append_pool c m mf t vs j i q u : ArrayAppendObservation c m mf t vs j i q ->
  words mf (Tiered 0 u)=words m (Tiered 0 u).
Proof.
  intro Frame; destruct (constructor_pool_separate c) as [RA SA].
  rewrite (Frame (Tiered 0 u) ltac:(cbn [arr]; congruence)).
  apply append_array_frame; intro Same; apply (f_equal arr) in Same; cbn [tierA tier0 arr] in Same; congruence.
Qed.
Theorem array_append_other_count c d m mf t u vs j i q : c<>d -> U t<2 -> U u<2 ->
  ArrayAppendObservation c m mf t vs j i q -> count (constructorSchema d) mf u=count (constructorSchema d) m u.
Proof.
  intros Different T V Frame.
  eapply column_push_other_count with (col:=0%nat);
    [intros a Col Slot; exact (Frame a Slot)|discriminate|congruence|exact T|exact V].
Qed.
Theorem array_append_other_field c d m mf t u vs j i q node f : c<>d ->
  ArrayAppendObservation c m mf t vs j i q -> field (constructorSchema d) mf u node f=field (constructorSchema d) m u node f.
Proof.
  intros Different Frame; destruct (constructor_arrays_distinct c d Different) as [RR [RS [SR SS]]].
  unfold field,readWord; rewrite (Frame (tierA (recordArray (constructorSchema d)) u) ltac:(cbn [tierA arr]; congruence)).
  rewrite (proj1 (append_other_constructor_arrays c d m t u vs j i q Different)); reflexivity.
Qed.
Theorem array_append_open c m mf t vs j i q : U t<2 -> ArrayAppendObservation c m mf t vs j i q ->
  readWord mf (tier0 1) (W 1)=readWord m (tier0 1) (W 1).
Proof.
  intros T Frame; eapply column_push_open_flag with (col:=0%nat);
    [intros a Col Slot; exact (Frame a Slot)|discriminate|exact T].
Qed.
Theorem array_append_string_record c m mf t u vs j i q node key : c<>CStr ->
  ArrayAppendObservation c m mf t vs j i q -> NameStringRecord m u node key -> NameStringRecord mf u node key.
Proof.
  intros Different Frame [Parent Bytes]; unfold NameStringRecord.
  rewrite !(array_append_other_field c CStr m mf t u vs j i q node _ Different Frame).
  split; [exact Parent|].
  rewrite (name_pool_bytes_frame m mf _ _ (array_append_pool c m mf t vs j i q false Frame)
    (array_append_pool c m mf t vs j i q true Frame)); exact Bytes.
Qed.
Theorem array_append_number_record c m mf t u vs j i q node key : c<>CNum ->
  ArrayAppendObservation c m mf t vs j i q -> NameNumberRecord m u node key -> NameNumberRecord mf u node key.
Proof.
  intros Different Frame [Parent Number]; unfold NameNumberRecord.
  rewrite !(array_append_other_field c CNum m mf t u vs j i q node _ Different Frame); auto.
Qed.
Print Assumptions array_append_string_record.
End AguaLArenaNameAppendFrames.
