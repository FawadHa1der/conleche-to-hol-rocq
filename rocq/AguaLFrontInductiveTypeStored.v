(** Full type-object metadata includes exact source CV parameters, every
    cardinality/Boolean cell and its entire ordered constructor-ID vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontSourceConstantPayload AguaLFrontInductiveIdVector.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontSourceConstantPayload AguaLFrontInductiveIdVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeStored.
Open Scope nat_scope.
Inductive TypeFieldValue:=TypeIgnored|TypeNatural(n:nat)|TypeBoolean(b:bool)|TypeParameters(values:list nat)|TypeIds(values:list nat).
Definition typeFieldOffset(index:nat):nat:=match index with
 |1=>3|2=>5|3=>6|4=>7|5=>1|6=>0|7=>8|8=>9|9=>10|10=>2|_=>0 end.
Definition typeFieldValue(record:IndTypeRec)(index:nat):TypeFieldValue:=match index with
 |0=>TypeIgnored|1=>TypeIds(typeCtors record)|2=>TypeBoolean(typeIsRec record)|3=>TypeBoolean(typeIsReflexive record)
 |4=>TypeBoolean(typeIsUnsafe record)|5=>TypeParameters(cvLevelParams(typeCV record))|6=>TypeNatural(cvName(typeCV record))
 |7=>TypeNatural(typeNumIndices record)|8=>TypeNatural(typeNumNested record)|9=>TypeNatural(typeNumParams record)|_=>TypeNatural(cvType(typeCV record))end.
Open Scope Z_scope.
Definition TypeFieldStored m base index record:=match typeFieldValue record index with
 |TypeIgnored=>True
 |TypeNatural value=>readWord m(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))=W(Z.of_nat value)/\Z.of_nat value<wordModulus
 |TypeBoolean flag=>readWord m(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))=(if flag then W 1 else W 0)
 |TypeParameters values=>exists pointer,readWord m(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))=pointer/\ListPointer m pointer values
 |TypeIds values=>exists pointer,readWord m(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))=pointer/\
   readWord m(tier0 70)(add base(W 4))=W(Z.of_nat(List.length values))/\IdVector m pointer values end.
Definition TypeSeen m base seen record:=forall index,(index<11)%nat->Nat.testbit seen index=true->TypeFieldStored m base index record.
Definition TypeStored m base record:=forall index,(index<11)%nat->TypeFieldStored m base index record.
Theorem type_seen_empty m base record:TypeSeen m base 0 record.
Proof. intros index Bound Bit;rewrite Nat.bits_0 in Bit;discriminate. Qed.
Theorem type_mask_bit index other:(index<11)%nat->(other<11)%nat->Nat.testbit(2^index)other=Nat.eqb index other.
Proof. intros Index Other;rewrite Nat.pow2_bits_eqb;reflexivity. Qed.
Theorem type_seen_required m base seen record:
 TypeSeen m base seen record->Nat.land seen 2046=2046%nat->TypeStored m base record.
Proof.
 intros Seen Complete index Bound;destruct index as[|index];[exact I|].
 apply Seen;[exact Bound|].
 pose proof(f_equal(fun n=>Nat.testbit n(Datatypes.S index))Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 2046(Datatypes.S index)=true).
 { do 10(destruct index as[|index];[reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
End AguaLFrontInductiveTypeStored.
Print Assumptions AguaLFrontInductiveTypeStored.type_seen_required.
