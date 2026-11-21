(** Constructor setters change one semantic field, while all other source
    fields retain distinct physical cells and optional value words. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceSlots.
Import ListNotations ScanTypes AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceSlots.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorValues.
Theorem ctor_field_offset_bound index:index<8->ctorFieldOffset index<10.
Proof. intro Bound;do 8(destruct index as[|index];[vm_compute;lia|]);lia. Qed.
Theorem ctor_natural_field_value record index value:CtorNaturalIndex index->
 ctorFieldValue(ctorNaturalSet record index value)index=CtorNatural value.
Proof. intros[->|[->|[->| ->]]];reflexivity. Qed.
Theorem ctor_natural_field_other record index value other:CtorNaturalIndex index->other<8->index<>other->
 ctorFieldValue(ctorNaturalSet record index value)other=ctorFieldValue record other.
Proof. intros[->|[->|[->| ->]]]Bound Different;do 8(destruct other as[|other];[try reflexivity;try congruence|]);lia. Qed.
Theorem ctor_natural_offset_field index:CtorNaturalIndex index->ctorFieldOffset index=ctorNaturalOffset index/\ctorNaturalOffset index<6.
Proof. intros[->|[->|[->| ->]]];vm_compute;auto with arith. Qed.
Theorem ctor_natural_offset_other index other:CtorNaturalIndex index->other<8->index<>other->ctorNaturalOffset index<>ctorFieldOffset other.
Proof. intros[->|[->|[->| ->]]]Bound Different;do 8(destruct other as[|other];[try lia;try discriminate|]);lia. Qed.
Theorem ctor_optional_field_value record index value:index<2->
 ctorFieldValue(ctorOptionalSet record index value)index=CtorOptional(Some value).
Proof. intro Bound;destruct index as[|[|index]];try reflexivity;lia. Qed.
Theorem ctor_optional_field_other record index value other:index<2->other<8->index<>other->
 ctorFieldValue(ctorOptionalSet record index value)other=ctorFieldValue record other.
Proof.
 intros Index Bound Different;do 2(destruct index as[|index];[do 8(destruct other as[|other];[try reflexivity;try congruence|]);lia|]);lia.
Qed.
Theorem ctor_optional_offset_field index:index<2->ctorFieldOffset index=ctorOptionalOffset index.
Proof. intro Bound;destruct index as[|[|index]];try reflexivity;lia. Qed.
Theorem ctor_optional_offset_other index other:index<2->other<8->index<>other->
 ctorOptionalOffset index<>ctorFieldOffset other/\ctorOptionalOffset index+1<>ctorFieldOffset other.
Proof.
 intros Index Bound Different;do 2(destruct index as[|index];[do 8(destruct other as[|other];[try lia;try(vm_compute;intuition lia)|]);lia|]);lia.
Qed.
End AguaLFrontInductiveCtorValues.
Print Assumptions AguaLFrontInductiveCtorValues.ctor_optional_field_other.
