(** Parameter pointer publication and the ignored all field advance the full
    source seen mask while keeping all previous recursor metadata valid. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontSourceConstantPayload AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecValues AguaLFrontInductiveRecTransport AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveRecPointerValues.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontSourceConstantPayload AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecValues AguaLFrontInductiveRecTransport AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveRecPointerValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSeenPointer.
Local Opaque U W add.
Theorem rec_seen_parameters m final base seen record pointer values:
 RecSeen m base seen record->RecordPreserved m final base(W 11)->
 readWord final(tier0 70)(add base(W 1))=pointer->ListPointer final pointer values->
 (forall other,U other<11->W 1<>other->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 RecSeen final base(Nat.lor seen 8)(recParametersSet record values).
Proof.
 intros Seen Preserved Read Pointer Other field Bound Bit.
 destruct(Nat.eq_dec field 3)as[Same|Different].
 - subst field;unfold RecFieldStored;rewrite rec_parameters_field_value;exists pointer;split;assumption.
 - change(Nat.testbit(Nat.lor seen(2^3))field=true)in Bit.
   rewrite Nat.lor_spec,rec_mask_bit in Bit by lia.
   assert(DiffBit:Nat.eqb 3 field=false)by(apply Nat.eqb_neq;lia);rewrite DiffBit,Bool.orb_false_r in Bit.
   specialize(Seen field Bound Bit);unfold RecFieldStored;rewrite rec_parameters_field_other by assumption;fold(RecFieldStored final base field record).
   destruct field as[|field];[exact I|].
   eapply rec_field_transport;[exact(record_preserved_frame _ _ _ _ Preserved)| | |exact Seen].
   + apply Other;[rewrite rec_offset_word;[pose proof(rec_field_offset_bound _ Bound);lia|apply rec_field_offset_bound;exact Bound]|].
     change(W(Z.of_nat 1)<>W(Z.of_nat(recFieldOffset(Datatypes.S field))));apply rec_offsets_different;
     [lia|apply rec_field_offset_bound;exact Bound|apply rec_parameters_offset_other;lia].
   + apply Other;[change(10<11);lia|intro Equal;apply(f_equal U)in Equal;change(1=10)in Equal;discriminate].
Qed.
Theorem rec_seen_preserved m final base seen record:
 RecSeen m base seen record->RecordPreserved m final base(W 11)->
 (forall offset,U offset<11->readWord final(tier0 70)(add base offset)=readWord m(tier0 70)(add base offset))->
 RecSeen final base seen record.
Proof.
 intros Seen Preserved Read field Bound Bit;eapply rec_field_transport;
 [exact(record_preserved_frame _ _ _ _ Preserved)| | |exact(Seen field Bound Bit)].
 - apply Read;rewrite rec_offset_word;pose proof(rec_field_offset_bound _ Bound);lia.
 - apply Read;change(10<11);lia.
Qed.
Theorem rec_seen_ignored m base seen record:RecSeen m base seen record->RecSeen m base(Nat.lor seen 1)record.
Proof.
 intros Seen field Bound Bit;destruct field as[|field];[exact I|].
 change(Nat.testbit(Nat.lor seen(2^0))(Datatypes.S field)=true)in Bit.
 rewrite Nat.lor_spec,rec_mask_bit in Bit by lia;cbn[Nat.eqb]in Bit;rewrite Bool.orb_false_r in Bit.
 exact(Seen(Datatypes.S field)Bound Bit).
Qed.
End AguaLFrontInductiveRecSeenPointer.
Print Assumptions AguaLFrontInductiveRecSeenPointer.rec_seen_parameters.
