(** The source parameter setter changes only the levelParams field; the
    source all reader drops its value without changing type-object metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Scan AguaLFrontInductiveTypeStored.
Import ListNotations ScanTypes AguaLFrontInductiveTypeStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypePointerValues.
Definition typeParametersSet(record:IndTypeRec)values:=Scan.set_typeCV(Scan.set_cvLevelParams values(typeCV record))record.
Theorem type_parameters_field_value record values:typeFieldValue(typeParametersSet record values)5=TypeParameters values.
Proof. reflexivity. Qed.
Theorem type_parameters_field_other record values index:index<11->index<>5->
 typeFieldValue(typeParametersSet record values)index=typeFieldValue record index.
Proof. intros Bound Different;do 11(destruct index as[|index];[try reflexivity;try congruence|]);lia. Qed.
Theorem type_parameters_offset_other index:0<index<11->index<>5->1<>typeFieldOffset index.
Proof. intros Bound Different;do 11(destruct index as[|index];[try lia;try discriminate|]);lia. Qed.
End AguaLFrontInductiveTypePointerValues.
Print Assumptions AguaLFrontInductiveTypePointerValues.type_parameters_field_other.
