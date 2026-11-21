(** Full typed recursor metadata includes its source parameter-list pointer,
    every scalar/Boolean cell, and the entire nested ordered rule vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontSourceConstantPayload AguaLFrontInductiveRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontSourceConstantPayload AguaLFrontInductiveRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecStored.
Open Scope nat_scope.
Inductive RecFieldValue:=RecIgnored|RecNatural(n:nat)|RecBoolean(b:bool)|RecParameters(values:list nat)|RecRules(values:list RuleRec).
Definition recFieldOffset(index:nat):nat:=match index with 1=>3|2=>4|3=>1|4=>0|10=>2|_=>index end.
Definition recFieldValue(record:IndRecRec)(index:nat):RecFieldValue:=match index with
 |0=>RecIgnored|1=>RecBoolean(recIsUnsafe record)|2=>RecBoolean(recK record)|3=>RecParameters(cvLevelParams(recCV record))
 |4=>RecNatural(cvName(recCV record))|5=>RecNatural(recNumIndices record)|6=>RecNatural(recNumMinors record)
 |7=>RecNatural(recNumMotives record)|8=>RecNatural(recNumParams record)|9=>RecRules(recRules record)|_=>RecNatural(cvType(recCV record))end.
Open Scope Z_scope.
Definition RecFieldStored m base index record:=match recFieldValue record index with
 |RecIgnored=>True
 |RecNatural value=>readWord m(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))=W(Z.of_nat value)/\Z.of_nat value<wordModulus
 |RecBoolean flag=>readWord m(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))=(if flag then W 1 else W 0)
 |RecParameters values=>exists pointer,readWord m(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))=pointer/\ListPointer m pointer values
 |RecRules values=>exists pointer,readWord m(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))=pointer/\
   readWord m(tier0 70)(add base(W 10))=W(Z.of_nat(List.length values))/\RuleVector m pointer values end.
Definition RecSeen m base seen record:=forall index,(index<11)%nat->Nat.testbit seen index=true->RecFieldStored m base index record.
Definition RecStored m base record:=forall index,(index<11)%nat->RecFieldStored m base index record.
Theorem rec_seen_empty m base record:RecSeen m base 0 record.
Proof. intros index Bound Bit;rewrite Nat.bits_0 in Bit;discriminate. Qed.
Theorem rec_mask_bit index other:(index<11)%nat->(other<11)%nat->Nat.testbit(2^index)other=Nat.eqb index other.
Proof.
 intros Index Other;rewrite Nat.pow2_bits_eqb;reflexivity.
Qed.
Theorem rec_seen_complete m base seen record:
 RecSeen m base seen record->Nat.land seen 2047=2047%nat->RecStored m base record.
Proof.
 intros Seen Complete index Bound;apply Seen;[exact Bound|].
 pose proof(f_equal(fun n=>Nat.testbit n index)Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 2047 index=true).
 { do 11(destruct index as[|index];[reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
End AguaLFrontInductiveRecStored.
Print Assumptions AguaLFrontInductiveRecStored.rec_seen_complete.
