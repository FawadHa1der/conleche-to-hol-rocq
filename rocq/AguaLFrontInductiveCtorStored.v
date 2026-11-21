(** Constructor metadata retains both optional presence flags and values,
    together with its full CV, unsafe flag and field/parameter cardinalities. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontSourceConstantPayload.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontSourceConstantPayload.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorStored.
Open Scope nat_scope.
Inductive CtorFieldValue:=CtorOptional(value:option nat)|CtorNatural(n:nat)|CtorBoolean(b:bool)|CtorParameters(values:list nat).
Definition ctorFieldOffset(index:nat):nat:=match index with 0=>6|1=>8|2=>3|3=>1|4=>0|5=>4|6=>5|_=>2 end.
Definition ctorFieldValue(record:IndCtorRec)(index:nat):CtorFieldValue:=match index with
 |0=>CtorOptional(ctorCidx record)|1=>CtorOptional(ctorInduct record)|2=>CtorBoolean(ctorIsUnsafe record)
 |3=>CtorParameters(cvLevelParams(ctorCV record))|4=>CtorNatural(cvName(ctorCV record))
 |5=>CtorNatural(ctorNumFields record)|6=>CtorNatural(ctorNumParams record)|_=>CtorNatural(cvType(ctorCV record))end.
Open Scope Z_scope.
Definition CtorFieldStored m base index record:=match ctorFieldValue record index with
 |CtorOptional None=>readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))=W 0
 |CtorOptional(Some value)=>readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))=W 1/\
   readWord m(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset index)))(W 1)))=W(Z.of_nat value)/\Z.of_nat value<wordModulus
 |CtorNatural value=>readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))=W(Z.of_nat value)/\Z.of_nat value<wordModulus
 |CtorBoolean flag=>readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))=(if flag then W 1 else W 0)
 |CtorParameters values=>exists pointer,readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))=pointer/\ListPointer m pointer values end.
Definition CtorSeen m base seen record:=forall index,(index<8)%nat->
 ((index<2)%nat\/Nat.testbit seen index=true)->CtorFieldStored m base index record.
Definition CtorStored m base record:=forall index,(index<8)%nat->CtorFieldStored m base index record.
Theorem ctor_seen_empty m base record:
 ctorCidx record=None->ctorInduct record=None->
 readWord m(tier0 70)(add base(W 6))=W 0->readWord m(tier0 70)(add base(W 8))=W 0->CtorSeen m base 0 record.
Proof.
 intros Cidx Induct First Second index Bound[Optional|Bit].
 - destruct index as[|[|index]];[cbn[CtorFieldStored ctorFieldValue ctorFieldOffset];rewrite Cidx;exact First|
 cbn[CtorFieldStored ctorFieldValue ctorFieldOffset];rewrite Induct;exact Second|lia].
 - rewrite Nat.bits_0 in Bit;discriminate.
Qed.
Theorem ctor_mask_bit index other:Nat.testbit(2^index)other=Nat.eqb index other.
Proof. rewrite Nat.pow2_bits_eqb;reflexivity. Qed.
Theorem ctor_seen_required m base seen record:
 CtorSeen m base seen record->Nat.land seen 252=252%nat->CtorStored m base record.
Proof.
 intros Seen Complete index Bound;apply Seen;[exact Bound|].
 destruct(Nat.lt_ge_cases index 2)as[Optional|Required];[left;exact Optional|right].
 pose proof(f_equal(fun n=>Nat.testbit n index)Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 252 index=true).
 { do 8(destruct index as[|index];[try lia;reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
End AguaLFrontInductiveCtorStored.
Print Assumptions AguaLFrontInductiveCtorStored.ctor_seen_required.
