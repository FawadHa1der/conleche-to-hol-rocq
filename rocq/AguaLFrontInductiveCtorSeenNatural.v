(** Actual ordinary constructor naturals preserve both optional flags/values
    even before those optional source fields have occurred. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorValues
 AguaLFrontInductiveCtorTransport AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorValues
 AguaLFrontInductiveCtorTransport AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSeenNatural.
Local Opaque U W add.
Theorem ctor_seen_natural m final base seen record index value:
 CtorNaturalIndex index->CtorSeen m base seen record->Z.of_nat value<wordModulus->RecordPreserved m final base(W 10)->
 readWord final(tier0 70)(add base(W(Z.of_nat(ctorNaturalOffset index))))=W(Z.of_nat value)->
 (forall other,U other<10->W(Z.of_nat(ctorNaturalOffset index))<>other->
 readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 CtorSeen final base(Nat.lor seen(2^index))(ctorNaturalSet record index value).
Proof.
 intros Index Seen Range Preserved Read Other field Bound Selected.
 destruct(ctor_natural_offset_field index Index)as[Offset OffsetBound].
 destruct(Nat.eq_dec index field)as[Same|Different].
 - subst field;unfold CtorFieldStored;rewrite ctor_natural_field_value by exact Index;rewrite Offset;split;assumption.
 - assert(Previous:(field<2)%nat\/Nat.testbit seen field=true).
   { destruct Selected as[Optional|Bit];[left;exact Optional|right].
     rewrite Nat.lor_spec,ctor_mask_bit in Bit.
     assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different);rewrite DiffBit,Bool.orb_false_r in Bit;exact Bit. }
   specialize(Seen field Bound Previous);unfold CtorFieldStored;rewrite ctor_natural_field_other by assumption;fold(CtorFieldStored final base field record).
   apply(ctor_field_transport m final base field record Bound(record_preserved_frame _ _ _ _ Preserved));[| |exact Seen].
   + apply Other.
     * rewrite rec_offset_word;[pose proof(ctor_field_offset_bound _ Bound);lia|pose proof(ctor_field_offset_bound _ Bound);lia].
     * apply rec_offsets_different;[lia|pose proof(ctor_field_offset_bound _ Bound);lia|apply ctor_natural_offset_other;assumption].
   + intro Optional;destruct field as[|[|field]];[| |lia].
     * change(readWord final(tier0 70)(add base(W 7))=readWord m(tier0 70)(add base(W 7))).
       apply Other;[change(7<10);lia|change(W(Z.of_nat(ctorNaturalOffset index))<>W(Z.of_nat 7));apply rec_offsets_different;lia].
     * change(readWord final(tier0 70)(add base(W 9))=readWord m(tier0 70)(add base(W 9))).
       apply Other;[change(9<10);lia|change(W(Z.of_nat(ctorNaturalOffset index))<>W(Z.of_nat 9));apply rec_offsets_different;lia].
Qed.
End AguaLFrontInductiveCtorSeenNatural.
Print Assumptions AguaLFrontInductiveCtorSeenNatural.ctor_seen_natural.
