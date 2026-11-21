(** Full raw block metadata includes all three ordered typed vectors, their
    physical pointer/count cells, and derived separation from the parent. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockStored.
Open Scope nat_scope.
Definition BlockState:Type:=(list IndCtorRec*list IndRecRec*list IndTypeRec)%type.
Inductive BlockFieldValue:=BlockIgnored|BlockConstructors(records:list IndCtorRec)|BlockRecursors(records:list IndRecRec)|BlockTypes(records:list IndTypeRec).
Definition blockFieldOffset(index:nat):nat:=match index with 1=>2|3=>4|_=>0 end.
Definition blockFieldValue(record:BlockState)(index:nat):BlockFieldValue:=let '(ctors,recs,types):=record in
 match index with 0=>BlockIgnored|1=>BlockConstructors ctors|2=>BlockIgnored|3=>BlockRecursors recs|_=>BlockTypes types end.
Definition blockLength(value:BlockFieldValue):nat:=match value with BlockIgnored=>0|BlockConstructors rs=>length rs|BlockRecursors rs=>length rs|BlockTypes rs=>length rs end.
Open Scope Z_scope.
Definition blockWidth(value:BlockFieldValue):Z:=match value with BlockConstructors _=>10|_=>11 end.
Definition BlockVector m pointer value:=match value with BlockIgnored=>True|BlockConstructors rs=>CtorVector m pointer rs|BlockRecursors rs=>RecVector m pointer rs|BlockTypes rs=>TypeVector m pointer rs end.
Definition BlockValueStored m base index value:=match value with BlockIgnored=>True|_=>exists pointer,
 readWord m(tier0 70)(add base(W(Z.of_nat(blockFieldOffset index))))=pointer/\
 readWord m(tier0 70)(add base(W(Z.of_nat(blockFieldOffset index+1))))=W(Z.of_nat(blockLength value))/\
 BlockVector m pointer value/\Z.of_nat(blockLength value)<wordModulus/\
 U base+U(W 6)<=U pointer/\U pointer-1+blockWidth value*Z.of_nat(blockLength value)<wordModulus end.
Definition BlockFieldStored m base index record:=BlockValueStored m base index(blockFieldValue record index).
Definition BlockSeen m base seen record:=forall index,(index<5)%nat->Nat.testbit seen index=true->BlockFieldStored m base index record.
Definition BlockStored m base record:=forall index,(index<5)%nat->BlockFieldStored m base index record.
Theorem block_seen_empty m base record:BlockSeen m base 0 record.
Proof. intros index Bound Bit;rewrite Nat.bits_0 in Bit;discriminate. Qed.
Theorem block_seen_required m base seen record:BlockSeen m base seen record->Nat.land seen 26=26%nat->BlockStored m base record.
Proof.
 intros Seen Complete index Bound;destruct record as[[ctors recs]types].
 destruct index as[|[|[|[|[|index]]]]];try lia;try exact I;
 apply Seen;try lia;
 match goal with|-Nat.testbit seen ?i=true=>pose proof(f_equal(fun n=>Nat.testbit n i)Complete)as Bit;
 cbn beta in Bit;rewrite Nat.land_spec in Bit;change(Nat.testbit seen i&&true=true)in Bit;
 rewrite Bool.andb_true_r in Bit;exact Bit end.
Qed.
End AguaLFrontInductiveBlockStored.
Print Assumptions AguaLFrontInductiveBlockStored.block_seen_required.
