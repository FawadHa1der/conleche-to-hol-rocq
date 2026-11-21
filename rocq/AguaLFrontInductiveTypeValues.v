(** Source type-object scalar setters update exactly one semantic field; their
    physical offsets are distinct from every other stored source field. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeStored.
Import ListNotations ScanTypes AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeValues.
Theorem type_natural_field_value record index value:TypeNaturalIndex index->
 typeFieldValue(typeNaturalSet record index value)index=TypeNatural value.
Proof. intros[->|[->|[->|[->| ->]]]];reflexivity. Qed.
Theorem type_natural_field_other record index value other:TypeNaturalIndex index->other<11->index<>other->
 typeFieldValue(typeNaturalSet record index value)other=typeFieldValue record other.
Proof.
 intros[->|[->|[->|[->| ->]]]]Bound Different;
 do 11(destruct other as[|other];[try reflexivity;try congruence|]);lia.
Qed.
Theorem type_natural_offset_field index:TypeNaturalIndex index->typeFieldOffset index=typeNaturalOffset index/\typeNaturalOffset index<11/\typeNaturalOffset index<>4.
Proof. intros[->|[->|[->|[->| ->]]]];vm_compute;intuition lia. Qed.
Theorem type_natural_offset_other index other:TypeNaturalIndex index->0<other<11->index<>other->
 typeNaturalOffset index<>typeFieldOffset other.
Proof.
 intros[->|[->|[->|[->| ->]]]]Bound Different;
 do 11(destruct other as[|other];[try lia;try(discriminate)|]);lia.
Qed.
Theorem type_field_offset_bound index:index<11->typeFieldOffset index<11.
Proof. intro Bound;do 11(destruct index as[|index];[vm_compute;lia|]);lia. Qed.
Theorem type_boolean_field_value record index value:(index=2\/index=3\/index=4)->
 typeFieldValue(typeBooleanSet record index value)index=TypeBoolean value.
Proof. intros[->|[->| ->]];reflexivity. Qed.
Theorem type_boolean_field_other record index value other:(index=2\/index=3\/index=4)->other<11->index<>other->
 typeFieldValue(typeBooleanSet record index value)other=typeFieldValue record other.
Proof. intros[->|[->| ->]]Bound Different;do 11(destruct other as[|other];[try reflexivity;try congruence|]);lia. Qed.
Theorem type_boolean_offset_field index:(index=2\/index=3\/index=4)->typeFieldOffset index=typeBooleanOffset index/\typeBooleanOffset index<11/\typeBooleanOffset index<>4.
Proof. intros[->|[->| ->]];vm_compute;intuition lia. Qed.
Theorem type_boolean_offset_other index other:(index=2\/index=3\/index=4)->0<other<11->index<>other->
 typeBooleanOffset index<>typeFieldOffset other.
Proof. intros[->|[->| ->]]Bound Different;do 11(destruct other as[|other];[try lia;try(discriminate)|]);lia. Qed.
End AguaLFrontInductiveTypeValues.
Print Assumptions AguaLFrontInductiveTypeValues.type_natural_field_other.
