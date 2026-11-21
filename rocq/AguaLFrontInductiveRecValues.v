(** Source recursor scalar setters update exactly one semantic field; their
    physical offsets are distinct from every other stored source field. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes AguaLFrontInductiveRecSourceSlots AguaLFrontInductiveRecStored.
Import ListNotations ScanTypes AguaLFrontInductiveRecSourceSlots AguaLFrontInductiveRecStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecValues.
Theorem rec_natural_field_value record index value:RecNaturalIndex index->
 recFieldValue(recNaturalSet record index value)index=RecNatural value.
Proof. intros[->|[->|[->|[->|[->| ->]]]]];reflexivity. Qed.
Theorem rec_natural_field_other record index value other:RecNaturalIndex index->other<11->index<>other->
 recFieldValue(recNaturalSet record index value)other=recFieldValue record other.
Proof.
 intros[->|[->|[->|[->|[->| ->]]]]]Bound Different;
 do 11(destruct other as[|other];[try reflexivity;try congruence|]);lia.
Qed.
Theorem rec_natural_offset_field index:RecNaturalIndex index->recFieldOffset index=recNaturalOffset index/\recNaturalOffset index<9.
Proof. intros[->|[->|[->|[->|[->| ->]]]]];vm_compute;auto with arith. Qed.
Theorem rec_natural_offset_other index other:RecNaturalIndex index->0<other<11->index<>other->
 recNaturalOffset index<>recFieldOffset other.
Proof.
 intros[->|[->|[->|[->|[->| ->]]]]]Bound Different;
 do 11(destruct other as[|other];[try lia;try(discriminate)|]);lia.
Qed.
Theorem rec_field_offset_bound index:index<11->recFieldOffset index<11.
Proof. intro Bound;do 11(destruct index as[|index];[vm_compute;lia|]);lia. Qed.
Theorem rec_boolean_field_value record index value:(index=1\/index=2)->
 recFieldValue(recBooleanSet record index value)index=RecBoolean value.
Proof. intros[->| ->];reflexivity. Qed.
Theorem rec_boolean_field_other record index value other:(index=1\/index=2)->other<11->index<>other->
 recFieldValue(recBooleanSet record index value)other=recFieldValue record other.
Proof. intros[->| ->]Bound Different;do 11(destruct other as[|other];[try reflexivity;try congruence|]);lia. Qed.
Theorem rec_boolean_offset_field index:(index=1\/index=2)->recFieldOffset index=recBooleanOffset index/\recBooleanOffset index<9.
Proof. intros[->| ->];vm_compute;auto with arith. Qed.
Theorem rec_boolean_offset_other index other:(index=1\/index=2)->0<other<11->index<>other->
 recBooleanOffset index<>recFieldOffset other.
Proof. intros[->| ->]Bound Different;do 11(destruct other as[|other];[try lia;try(discriminate)|]);lia. Qed.
End AguaLFrontInductiveRecValues.
Print Assumptions AguaLFrontInductiveRecValues.rec_natural_field_other.
