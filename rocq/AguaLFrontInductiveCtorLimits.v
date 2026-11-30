(** Parser-derived constructor limits include optional fields even when their
    source bit is absent; default None satisfies the invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words ScanTypes AguaLFrontInductiveCtorStored.
Import ListNotations X64Words ScanTypes AguaLFrontInductiveCtorStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorLimits.
Definition CtorLimitValue value:=match value with
 |CtorNatural n|CtorOptional(Some n)=>Z.of_nat n<1000000000000000000
 |_=>True end.
Definition CtorLimitsSeen seen record:=forall index,(index<8)%nat->
 ((index<2)%nat\/Nat.testbit seen index=true)->CtorLimitValue(ctorFieldValue record index).
Definition CtorLimits record:=forall index,(index<8)%nat->CtorLimitValue(ctorFieldValue record index).
Theorem ctor_limits_empty record:ctorCidx record=None->ctorInduct record=None->CtorLimitsSeen 0 record.
Proof.
 intros Cidx Induct index Bound[Optional|Bit].
 - destruct index as[|[|index]];[cbn[ctorFieldValue];rewrite Cidx;exact I|cbn[ctorFieldValue];rewrite Induct;exact I|lia].
 - rewrite Nat.bits_0 in Bit;discriminate.
Qed.
Theorem ctor_limits_required seen record:CtorLimitsSeen seen record->Nat.land seen 252=252%nat->CtorLimits record.
Proof.
 intros Seen Complete index Bound;apply Seen;[exact Bound|].
 destruct(Nat.lt_ge_cases index 2)as[Optional|Required];[left;exact Optional|right].
 pose proof(f_equal(fun n=>Nat.testbit n index)Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 252 index=true).
 { do 8(destruct index as[|index];[try lia;reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
Theorem ctor_limits_update seen record next index:
 CtorLimitsSeen seen record->CtorLimitValue(ctorFieldValue next index)->
 (forall other,(other<8)%nat->index<>other->ctorFieldValue next other=ctorFieldValue record other)->
 CtorLimitsSeen(Nat.lor seen(2^index))next.
Proof.
 intros Seen Value Other field Bound Selected;destruct(Nat.eq_dec index field)as[<-|Different];[exact Value|].
 rewrite Other by assumption;apply Seen;[exact Bound|].
 destruct Selected as[Optional|Bit];[left;exact Optional|right].
 rewrite Nat.lor_spec,ctor_mask_bit in Bit.
 assert(DiffBit:Nat.eqb index field=false)by(apply Nat.eqb_neq;exact Different).
 rewrite DiffBit,Bool.orb_false_r in Bit;exact Bit.
Qed.
Theorem ctor_limits_arithmetic record:CtorLimits record->
 Z.of_nat(ctorNumParams record)<1000000000000000000/\
 Z.of_nat(ctorNumFields record)<1000000000000000000.
Proof. intro Limits;split;[exact(Limits 6%nat ltac:(lia))|exact(Limits 5%nat ltac:(lia))]. Qed.
End AguaLFrontInductiveCtorLimits.
Print Assumptions AguaLFrontInductiveCtorLimits.ctor_limits_required.
