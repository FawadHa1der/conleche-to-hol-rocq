(** Parser-origin arithmetic and list-count limits are retained beside the
    existing physical recursor invariant. They are not inferred merely from
    a truncated word stored in the heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words ScanTypes AguaLFrontInductiveRecStored.
Import ListNotations X64Words ScanTypes AguaLFrontInductiveRecStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecLimits.
Definition RecLimitValue value:=match value with
 |RecNatural n=>Z.of_nat n<1000000000000000000
 |RecRules values=>Z.of_nat(List.length values)<wordModulus
 |_=>True end.
Definition RecLimitsSeen seen record:=forall index,(index<11)%nat->Nat.testbit seen index=true->RecLimitValue(recFieldValue record index).
Definition RecLimits record:=forall index,(index<11)%nat->RecLimitValue(recFieldValue record index).
Theorem rec_limits_empty record:RecLimitsSeen 0 record.
Proof. intros index Bound Bit;rewrite Nat.bits_0 in Bit;discriminate. Qed.
Theorem rec_limits_required seen record:RecLimitsSeen seen record->Nat.land seen 2046=2046%nat->RecLimits record.
Proof.
 intros Seen Complete index Bound;destruct index as[|index];[exact I|].
 apply Seen;[exact Bound|].
 pose proof(f_equal(fun n=>Nat.testbit n(Datatypes.S index))Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 2046(Datatypes.S index)=true).
 { do 10(destruct index as[|index];[reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
Theorem rec_limits_update seen record next index:
 (index<11)%nat->RecLimitsSeen seen record->RecLimitValue(recFieldValue next index)->
 (forall other,(other<11)%nat->index<>other->recFieldValue next other=recFieldValue record other)->
 RecLimitsSeen(Nat.lor seen(2^index))next.
Proof.
 intros Index Seen Value Other field Bound Bit;destruct(Nat.eq_dec index field)as[<-|Different];[exact Value|].
 rewrite Nat.lor_spec,rec_mask_bit in Bit by assumption.
 assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different).
 rewrite DiffBit,Bool.orb_false_r in Bit;rewrite Other by assumption;apply Seen;assumption.
Qed.
Theorem rec_limits_arithmetic record:RecLimits record->
 Z.of_nat(recNumParams record)<1000000000000000000/\
 Z.of_nat(recNumMotives record)<1000000000000000000/\
 Z.of_nat(recNumMinors record)<1000000000000000000/\
 Z.of_nat(recNumIndices record)<1000000000000000000/\
 Z.of_nat(List.length(recRules record))<wordModulus.
Proof. intro Limits;repeat split;[exact(Limits 8%nat ltac:(lia))|exact(Limits 7%nat ltac:(lia))|exact(Limits 6%nat ltac:(lia))|exact(Limits 5%nat ltac:(lia))|exact(Limits 9%nat ltac:(lia))]. Qed.
End AguaLFrontInductiveRecLimits.
Print Assumptions AguaLFrontInductiveRecLimits.rec_limits_required.
