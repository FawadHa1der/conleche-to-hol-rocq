(** Each actual Boolean-field result advances the full type-object seen-field
    invariant while retaining all earlier scalar, pointer and constructor-ID metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeValues AguaLFrontInductiveTypeTransport AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeValues AguaLFrontInductiveTypeTransport AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSeenBoolean.
Local Opaque U W add.
Theorem type_seen_boolean m final base seen record index(value:bool):
 (index=2%nat\/index=3%nat\/index=4%nat)->TypeSeen m base seen record->RecordPreserved m final base(W 11)->
 readWord final(tier0 70)(add base(W(Z.of_nat(typeBooleanOffset index))))=(if value then W 1 else W 0)->
 (forall other,U other<11->W(Z.of_nat(typeBooleanOffset index))<>other->
 readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 TypeSeen final base(Nat.lor seen(2^index))(typeBooleanSet record index value).
Proof.
 intros Index Seen Preserved Read Other field Bound Bit.
 assert(IndexBound:(index<11)%nat)by(destruct Index as[->|[->| ->]];lia).
 destruct(type_boolean_offset_field index Index)as[Offset[OffsetBound NotCount]].
 destruct(Nat.eq_dec index field)as[Same|Different].
 - subst field;unfold TypeFieldStored;rewrite type_boolean_field_value by exact Index;rewrite Offset;exact Read.
 - rewrite Nat.lor_spec,type_mask_bit in Bit by assumption.
   assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different);rewrite DiffBit,Bool.orb_false_r in Bit.
   specialize(Seen field Bound Bit);unfold TypeFieldStored;rewrite type_boolean_field_other by assumption;fold(TypeFieldStored final base field record).
   destruct field as[|field];[exact I|].
   eapply type_field_transport;[exact(record_preserved_frame _ _ _ _ Preserved)| | |exact Seen].
   + apply Other;[rewrite rec_offset_word;[pose proof(type_field_offset_bound _ Bound);lia|apply type_field_offset_bound;exact Bound]|].
     apply rec_offsets_different;[lia|apply type_field_offset_bound;exact Bound|apply type_boolean_offset_other;[exact Index|lia|exact Different]].
   + apply Other;[change(4<11);lia|].
     change(W(Z.of_nat(typeBooleanOffset index))<>W(Z.of_nat 4));apply rec_offsets_different;lia.
Qed.
End AguaLFrontInductiveTypeSeenBoolean.
Print Assumptions AguaLFrontInductiveTypeSeenBoolean.type_seen_boolean.
