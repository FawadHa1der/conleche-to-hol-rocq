(** The source parameter setter changes only the levelParams field; the
    source all reader drops its value without changing recursor metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Scan AguaLFrontInductiveRecStored.
Import ListNotations ScanTypes AguaLFrontInductiveRecStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecPointerValues.
Definition recParametersSet(record:IndRecRec)values:=Scan.set_recCV(Scan.set_cvLevelParams values(recCV record))record.
Theorem rec_parameters_field_value record values:recFieldValue(recParametersSet record values)3=RecParameters values.
Proof. reflexivity. Qed.
Theorem rec_parameters_field_other record values index:index<11->index<>3->
 recFieldValue(recParametersSet record values)index=recFieldValue record index.
Proof. intros Bound Different;do 11(destruct index as[|index];[try reflexivity;try congruence|]);lia. Qed.
Theorem rec_parameters_offset_other index:0<index<11->index<>3->1<>recFieldOffset index.
Proof. intros Bound Different;do 11(destruct index as[|index];[try lia;try discriminate|]);lia. Qed.
End AguaLFrontInductiveRecPointerValues.
Print Assumptions AguaLFrontInductiveRecPointerValues.rec_parameters_field_other.
