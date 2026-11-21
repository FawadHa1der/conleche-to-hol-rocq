(** Each actual Boolean-field result advances the full recursor seen-field
    invariant while retaining all earlier scalar, pointer and rule metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecSourceSlots
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecValues AguaLFrontInductiveRecTransport AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecSourceSlots
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecValues AguaLFrontInductiveRecTransport AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSeenBoolean.
Local Opaque U W add.
Theorem rec_seen_boolean m final base seen record index(value:bool):
 (index=1%nat\/index=2%nat)->RecSeen m base seen record->RecordPreserved m final base(W 11)->
 readWord final(tier0 70)(add base(W(Z.of_nat(recBooleanOffset index))))=(if value then W 1 else W 0)->
 (forall other,U other<11->W(Z.of_nat(recBooleanOffset index))<>other->
 readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 RecSeen final base(Nat.lor seen(2^index))(recBooleanSet record index value).
Proof.
 intros Index Seen Preserved Read Other field Bound Bit.
 assert(IndexBound:(index<11)%nat)by(destruct Index as[->| ->];lia).
 destruct(rec_boolean_offset_field index Index)as[Offset OffsetBound].
 destruct(Nat.eq_dec index field)as[Same|Different].
 - subst field;unfold RecFieldStored;rewrite rec_boolean_field_value by exact Index;rewrite Offset;exact Read.
 - rewrite Nat.lor_spec,rec_mask_bit in Bit by assumption.
   assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different);rewrite DiffBit,Bool.orb_false_r in Bit.
   specialize(Seen field Bound Bit);unfold RecFieldStored;rewrite rec_boolean_field_other by assumption;fold(RecFieldStored final base field record).
   destruct field as[|field];[exact I|].
   eapply rec_field_transport;[exact(record_preserved_frame _ _ _ _ Preserved)| | |exact Seen].
   + apply Other;[rewrite rec_offset_word;[pose proof(rec_field_offset_bound _ Bound);lia|apply rec_field_offset_bound;exact Bound]|].
     apply rec_offsets_different;[lia|apply rec_field_offset_bound;exact Bound|apply rec_boolean_offset_other;[exact Index|lia|exact Different]].
   + apply Other;[change(10<11);lia|].
     change(W(Z.of_nat(recBooleanOffset index))<>W(Z.of_nat 10));apply rec_offsets_different;lia.
Qed.
End AguaLFrontInductiveRecSeenBoolean.
Print Assumptions AguaLFrontInductiveRecSeenBoolean.rec_seen_boolean.
