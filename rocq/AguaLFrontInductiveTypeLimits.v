(** Parser-origin arithmetic and list-count limits are retained beside the
    existing physical type invariant. They are not inferred merely from
    a truncated word stored in the heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words ScanTypes AguaLFrontInductiveTypeStored.
Import ListNotations X64Words ScanTypes AguaLFrontInductiveTypeStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeLimits.
Definition TypeLimitValue value:=match value with
 |TypeNatural n=>Z.of_nat n<1000000000000000000
 |_=>True end.
Definition TypeLimitsSeen seen record:=forall index,(index<11)%nat->Nat.testbit seen index=true->TypeLimitValue(typeFieldValue record index).
Definition TypeLimits record:=forall index,(index<11)%nat->TypeLimitValue(typeFieldValue record index).
Theorem type_limits_empty record:TypeLimitsSeen 0 record.
Proof. intros index Bound Bit;rewrite Nat.bits_0 in Bit;discriminate. Qed.
Theorem type_limits_required seen record:TypeLimitsSeen seen record->Nat.land seen 2046=2046%nat->TypeLimits record.
Proof.
 intros Seen Complete index Bound;destruct index as[|index];[exact I|].
 apply Seen;[exact Bound|].
 pose proof(f_equal(fun n=>Nat.testbit n(Datatypes.S index))Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 2046(Datatypes.S index)=true).
 { do 10(destruct index as[|index];[reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
Theorem type_limits_update seen record next index:
 (index<11)%nat->TypeLimitsSeen seen record->TypeLimitValue(typeFieldValue next index)->
 (forall other,(other<11)%nat->index<>other->typeFieldValue next other=typeFieldValue record other)->
 TypeLimitsSeen(Nat.lor seen(2^index))next.
Proof.
 intros Index Seen Value Other field Bound Bit;destruct(Nat.eq_dec index field)as[<-|Different];[exact Value|].
 rewrite Nat.lor_spec,type_mask_bit in Bit by assumption.
 assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different).
 rewrite DiffBit,Bool.orb_false_r in Bit;rewrite Other by assumption;apply Seen;assumption.
Qed.
Theorem type_limits_arithmetic record:TypeLimits record->
 Z.of_nat(typeNumParams record)<1000000000000000000/\
 Z.of_nat(typeNumIndices record)<1000000000000000000/\
 Z.of_nat(typeNumNested record)<1000000000000000000.
Proof. intro Limits;repeat split;[exact(Limits 9%nat ltac:(lia))|exact(Limits 7%nat ltac:(lia))|exact(Limits 8%nat ltac:(lia))]. Qed.
End AguaLFrontInductiveTypeLimits.
Print Assumptions AguaLFrontInductiveTypeLimits.type_limits_required.
