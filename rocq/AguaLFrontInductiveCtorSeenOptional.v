(** Each original optional constructor field changes its exact flag/value
    pair and retains every other field, including the other optional pair. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorValues AguaLFrontInductiveCtorOptionalWords
 AguaLFrontInductiveCtorTransport AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorValues AguaLFrontInductiveCtorOptionalWords
 AguaLFrontInductiveCtorTransport AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSeenOptional.
Local Opaque U W add.
Theorem ctor_seen_optional m final base seen record index value:
 (index<2)%nat->CtorSeen m base seen record->Z.of_nat value<wordModulus->RecordPreserved m final base(W 10)->
 readWord final(tier0 70)(add base(W(Z.of_nat(ctorOptionalOffset index))))=W 1->
 readWord final(tier0 70)(add base(add(W(Z.of_nat(ctorOptionalOffset index)))(W 1)))=W(Z.of_nat value)->
 (forall other,U other<10->W(Z.of_nat(ctorOptionalOffset index))<>other->add(W(Z.of_nat(ctorOptionalOffset index)))(W 1)<>other->
 readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 CtorSeen final base(Nat.lor seen(2^index))(ctorOptionalSet record index value).
Proof.
 intros Index Seen Range Preserved Flag Read Other field Bound Selected.
 pose proof(ctor_optional_word_bound index Index)as WordBound.
 destruct(Nat.eq_dec index field)as[Same|Different].
 - subst field;unfold CtorFieldStored;rewrite ctor_optional_field_value by exact Index.
   rewrite ctor_optional_offset_field by exact Index;split;[exact Flag|split;assumption].
 - assert(Previous:(field<2)%nat\/Nat.testbit seen field=true).
   { destruct Selected as[Optional|Bit];[left;exact Optional|right].
     rewrite Nat.lor_spec,ctor_mask_bit in Bit.
     assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different);rewrite DiffBit,Bool.orb_false_r in Bit;exact Bit. }
   specialize(Seen field Bound Previous);unfold CtorFieldStored;rewrite ctor_optional_field_other by assumption;fold(CtorFieldStored final base field record).
   apply(ctor_field_transport m final base field record Bound(record_preserved_frame _ _ _ _ Preserved));[| |exact Seen].
   + destruct(ctor_optional_offset_other index field Index Bound Different)as[First Second].
     apply Other.
     * rewrite rec_offset_word;pose proof(ctor_field_offset_bound field Bound);lia.
     * apply rec_offsets_different;pose proof(ctor_field_offset_bound field Bound);lia.
     * rewrite ctor_optional_successor by exact Index;apply rec_offsets_different;pose proof(ctor_field_offset_bound field Bound);lia.
   + intro Optional;destruct(ctor_optional_other_value index field Index Optional Different)as[First Second].
     apply Other;[|exact First|exact Second].
     destruct field as[|[|field]];[change(7<10);lia|change(9<10);lia|lia].
Qed.
End AguaLFrontInductiveCtorSeenOptional.
Print Assumptions AguaLFrontInductiveCtorSeenOptional.ctor_seen_optional.
