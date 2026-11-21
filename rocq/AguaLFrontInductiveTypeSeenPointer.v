(** Parameter pointer publication and the ignored all field advance the full
    source seen mask while keeping all previous type-object metadata valid. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontSourceConstantPayload AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeValues AguaLFrontInductiveTypeTransport AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveTypePointerValues.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontSourceConstantPayload AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeValues AguaLFrontInductiveTypeTransport AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveTypePointerValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSeenPointer.
Local Opaque U W add.
Theorem type_seen_parameters m final base seen record pointer values:
 TypeSeen m base seen record->RecordPreserved m final base(W 11)->
 readWord final(tier0 70)(add base(W 1))=pointer->ListPointer final pointer values->
 (forall other,U other<11->W 1<>other->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 TypeSeen final base(Nat.lor seen 32)(typeParametersSet record values).
Proof.
 intros Seen Preserved Read Pointer Other field Bound Bit.
 destruct(Nat.eq_dec field 5)as[Same|Different].
 - subst field;unfold TypeFieldStored;rewrite type_parameters_field_value;exists pointer;split;assumption.
 - change(Nat.testbit(Nat.lor seen(2^5))field=true)in Bit.
   rewrite Nat.lor_spec,type_mask_bit in Bit by lia.
   assert(DiffBit:Nat.eqb 5 field=false)by(apply Nat.eqb_neq;lia);rewrite DiffBit,Bool.orb_false_r in Bit.
   specialize(Seen field Bound Bit);unfold TypeFieldStored;rewrite type_parameters_field_other by assumption;fold(TypeFieldStored final base field record).
   destruct field as[|field];[exact I|].
   eapply type_field_transport;[exact(record_preserved_frame _ _ _ _ Preserved)| | |exact Seen].
   + apply Other;[rewrite rec_offset_word;[pose proof(type_field_offset_bound _ Bound);lia|apply type_field_offset_bound;exact Bound]|].
     change(W(Z.of_nat 1)<>W(Z.of_nat(typeFieldOffset(Datatypes.S field))));apply rec_offsets_different;
     [lia|apply type_field_offset_bound;exact Bound|apply type_parameters_offset_other;lia].
   + apply Other;[change(4<11);lia|intro Equal;apply(f_equal U)in Equal;change(1=4)in Equal;discriminate].
Qed.
Theorem type_seen_preserved m final base seen record:
 TypeSeen m base seen record->RecordPreserved m final base(W 11)->
 (forall offset,U offset<11->readWord final(tier0 70)(add base offset)=readWord m(tier0 70)(add base offset))->
 TypeSeen final base seen record.
Proof.
 intros Seen Preserved Read field Bound Bit;eapply type_field_transport;
 [exact(record_preserved_frame _ _ _ _ Preserved)| | |exact(Seen field Bound Bit)].
 - apply Read;rewrite rec_offset_word;pose proof(type_field_offset_bound _ Bound);lia.
 - apply Read;change(4<11);lia.
Qed.
Theorem type_seen_ignored m base seen record:TypeSeen m base seen record->TypeSeen m base(Nat.lor seen 1)record.
Proof.
 intros Seen field Bound Bit;destruct field as[|field];[exact I|].
 change(Nat.testbit(Nat.lor seen(2^0))(Datatypes.S field)=true)in Bit.
 rewrite Nat.lor_spec,type_mask_bit in Bit by lia;cbn[Nat.eqb]in Bit;rewrite Bool.orb_false_r in Bit.
 exact(Seen(Datatypes.S field)Bound Bit).
Qed.
End AguaLFrontInductiveTypeSeenPointer.
Print Assumptions AguaLFrontInductiveTypeSeenPointer.type_seen_parameters.
