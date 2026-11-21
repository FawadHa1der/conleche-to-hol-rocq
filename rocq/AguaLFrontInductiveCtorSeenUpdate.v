(** A single accepted constructor field advances its exact source mask;
    all optional metadata remains valid even when its bit was not present. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorTransport.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorTransport.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSeenUpdate.
Theorem ctor_seen_update m final base seen record index next:
 CtorSeen m base seen record->RecordPreserved m final base(W 10)->CtorFieldStored final base index next->
 (forall field,(field<8)%nat->index<>field->ctorFieldValue next field=ctorFieldValue record field)->
 (forall field,(field<8)%nat->index<>field->
 readWord final(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset field))))=readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset field))))/\
 ((field<2)%nat->readWord final(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset field)))(W 1)))=
 readWord m(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset field)))(W 1)))))->
 CtorSeen final base(Nat.lor seen(2^index))next.
Proof.
 intros Seen Preserved Current Values Cells field Bound Selected;destruct(Nat.eq_dec index field)as[Same|Different].
 - subst field;exact Current.
 - assert(Previous:(field<2)%nat\/Nat.testbit seen field=true).
   { destruct Selected as[Optional|Bit];[left;exact Optional|right].
     rewrite Nat.lor_spec,ctor_mask_bit in Bit.
     assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different);rewrite DiffBit,Bool.orb_false_r in Bit;exact Bit. }
   unfold CtorFieldStored;rewrite Values by assumption;fold(CtorFieldStored final base field record).
   destruct(Cells field Bound Different)as[Cell Next].
   exact(ctor_field_transport m final base field record Bound(record_preserved_frame _ _ _ _ Preserved)Cell Next(Seen field Bound Previous)).
Qed.
End AguaLFrontInductiveCtorSeenUpdate.
Print Assumptions AguaLFrontInductiveCtorSeenUpdate.ctor_seen_update.
