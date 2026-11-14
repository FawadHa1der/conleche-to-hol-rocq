(** Pool append preserves every constructor record, count, slot and layout.
    Only the allocated pool prefix needs a separate content argument. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaRelation AguaLArenaAppendFrames AguaLArenaConstructorSeparation AguaLArenaNameAppendFrames
  AguaLFrontStringWriteFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaRelation AguaLArenaAppendFrames AguaLArenaConstructorSeparation AguaLArenaNameAppendFrames AguaLFrontStringWriteFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringArenaFrame.
Local Opaque word byte U W add mul.
Theorem string_constructor_arrays c m final t : StringWriteFrame m final ->
  words final(tierA(recordArray(constructorSchema c))t)=words m(tierA(recordArray(constructorSchema c))t) /\
  words final(tierA(slotArray(constructorSchema c))t)=words m(tierA(slotArray(constructorSchema c))t).
Proof.
  intro Frame;destruct(constructor_pool_separate c)as[R S];split;
    apply(string_frame_arrays _ _ Frame);cbn[tierA arr];try assumption;
    intro Same;apply(f_equal arr)in Same;cbn[tierA tier0 arr]in Same.
  - exact(records_ctl_distinct _ (constructor_schema_wf c) Same).
  - exact(slots_ctl_distinct _ (constructor_schema_wf c) Same).
Qed.
Theorem string_constructor_count c m final t : U t<2 -> StringWriteFrame m final ->
  count(constructorSchema c)final t=count(constructorSchema c)m t.
Proof.
  intros Tier Frame;unfold count;apply(string_frame_control _ _ Frame).
  intro Same;apply(f_equal U)in Same;rewrite zero_unsigned,count_address_value in Same
    by(try apply constructor_schema_wf;exact Tier).
  pose proof(count_bounds _ (constructor_schema_wf c));pose proof(U_range t);lia.
Qed.
Theorem string_constructor_field c m final t i f : StringWriteFrame m final ->
  field(constructorSchema c)final t i f=field(constructorSchema c)m t i f.
Proof. intro Frame;unfold field,readWord;rewrite(proj1(string_constructor_arrays c m final t Frame));reflexivity. Qed.
Theorem string_generation m final : StringWriteFrame m final ->
  readWord final(tier0 1)(W 62)=readWord m(tier0 1)(W 62).
Proof. intro Frame;apply(string_frame_control _ _ Frame);discriminate. Qed.
Theorem string_open m final : StringWriteFrame m final ->
  readWord final(tier0 1)(W 1)=readWord m(tier0 1)(W 1).
Proof. intro Frame;apply(string_frame_control _ _ Frame);discriminate. Qed.
Theorem string_constructor_slot c m final t j : StringWriteFrame m final ->
  slotValue(constructorSchema c)final t j=slotValue(constructorSchema c)m t j /\
  slotKey(constructorSchema c)final t j=slotKey(constructorSchema c)m t j.
Proof.
  intro Frame;unfold slotValue,slotKey,slotAddress,slotStart,slotOffset,slotBase.
  rewrite(string_generation m final Frame);unfold readWord;
    rewrite(proj2(string_constructor_arrays c m final t Frame));split;reflexivity.
Qed.
Theorem string_constructor_layout c m final t : StringWriteFrame m final ->
  TierLayout(constructorSchema c)m t -> TierLayout(constructorSchema c)final t.
Proof.
  intros Frame Layout;unfold TierLayout,slotCount,slotOffset,readWord in *.
  rewrite(proj2(string_constructor_arrays c m final t Frame));exact Layout.
Qed.
Print Assumptions string_constructor_field.
Print Assumptions string_constructor_slot.
Print Assumptions string_constructor_layout.
End AguaLFrontStringArenaFrame.
