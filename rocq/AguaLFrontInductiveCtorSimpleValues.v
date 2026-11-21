(** The constructor unsafe and parameter setters each change exactly one
    source field and have disjoint physical locations from all other fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Scan AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSimpleSlots.
Import ListNotations ScanTypes AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSimpleSlots.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSimpleValues.
Theorem ctor_boolean_field_value record flag:ctorFieldValue(Scan.set_ctorIsUnsafe flag record)2=CtorBoolean flag.
Proof. reflexivity. Qed.
Theorem ctor_boolean_field_other record flag field:field<8->field<>2->
 ctorFieldValue(Scan.set_ctorIsUnsafe flag record)field=ctorFieldValue record field.
Proof. intros Bound Different;do 8(destruct field as[|field];[try reflexivity;try congruence|]);lia. Qed.
Theorem ctor_boolean_offset_other field:field<8->field<>2->3<>ctorFieldOffset field.
Proof. intros Bound Different;do 8(destruct field as[|field];[try lia;try discriminate|]);lia. Qed.
Theorem ctor_parameters_field_value record values:ctorFieldValue(ctorParametersSet record values)3=CtorParameters values.
Proof. reflexivity. Qed.
Theorem ctor_parameters_field_other record values field:field<8->field<>3->
 ctorFieldValue(ctorParametersSet record values)field=ctorFieldValue record field.
Proof. intros Bound Different;do 8(destruct field as[|field];[try reflexivity;try congruence|]);lia. Qed.
Theorem ctor_parameters_offset_other field:field<8->field<>3->1<>ctorFieldOffset field.
Proof. intros Bound Different;do 8(destruct field as[|field];[try lia;try discriminate|]);lia. Qed.
End AguaLFrontInductiveCtorSimpleValues.
