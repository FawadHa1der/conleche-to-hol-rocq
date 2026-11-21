(** The original constructor-ID vector and its publication advance the complete
    type-object seen invariant while retaining every other accepted source field. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame Scan
 AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored AguaLFrontInductiveRecOffsetWords
 AguaLFrontInductiveTypeIdsValues AguaLFrontInductiveTypeMixedTransport.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored AguaLFrontInductiveRecOffsetWords
 AguaLFrontInductiveTypeIdsValues AguaLFrontInductiveTypeMixedTransport.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSeenIds.
Local Opaque U W add.
Theorem type_seen_ids m final base seen record vector values:
 TypeSeen m base seen record->WordStoreFrame[70;71]%nat m final->
 readWord final(tier0 70)(add base(W 3))=vector->
 readWord final(tier0 70)(add base(W 4))=W(Z.of_nat(List.length values))->IdVector final vector values->
 (forall other,U other<11->W 3<>other->W 4<>other->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 TypeSeen final base(Nat.lor seen 2)(Scan.set_typeCtors values record).
Proof.
 intros Seen Frame Pointer Count Vector Other field Bound Bit.
 destruct(Nat.eq_dec field 1)as[Same|Different].
 - subst field;unfold TypeFieldStored;rewrite type_ids_field_value;exists vector;split;[exact Pointer|split;assumption].
 - change(Nat.testbit(Nat.lor seen(2^1))field=true)in Bit.
   rewrite Nat.lor_spec,type_mask_bit in Bit by lia.
   assert(DiffBit:Nat.eqb 1 field=false)by(apply Nat.eqb_neq;lia);rewrite DiffBit,Bool.orb_false_r in Bit.
   specialize(Seen field Bound Bit);unfold TypeFieldStored;rewrite type_ids_field_other by assumption;fold(TypeFieldStored final base field record).
   destruct field as[|field];[exact I|].
   eapply type_field_mixed_transport;[exact Bound|exact Different|exact Frame| |exact Seen].
   destruct(type_ids_offset_other(Datatypes.S field)ltac:(lia)Different)as[Offset[NotPointer NotCount]].
   apply Other.
   + rewrite rec_offset_word by exact Offset;lia.
   + change(W(Z.of_nat 3)<>W(Z.of_nat(typeFieldOffset(Datatypes.S field))));apply rec_offsets_different;lia.
   + change(W(Z.of_nat 4)<>W(Z.of_nat(typeFieldOffset(Datatypes.S field))));apply rec_offsets_different;lia.
Qed.
End AguaLFrontInductiveTypeSeenIds.
Print Assumptions AguaLFrontInductiveTypeSeenIds.type_seen_ids.
