(** The strict source ctors setter changes only its complete constructor-ID
    payload; every other physical field lies outside its pointer/count pair. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Scan AguaLFrontInductiveTypeStored.
Import ListNotations ScanTypes AguaLFrontInductiveTypeStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeIdsValues.
Theorem type_ids_field_value record values:typeFieldValue(Scan.set_typeCtors values record)1=TypeIds values.
Proof. reflexivity. Qed.
Theorem type_ids_field_other record values index:index<11->index<>1->
 typeFieldValue(Scan.set_typeCtors values record)index=typeFieldValue record index.
Proof. intros Bound Different;do 11(destruct index as[|index];[try reflexivity;try congruence|]);lia. Qed.
Theorem type_ids_offset_other index:0<index<11->index<>1->typeFieldOffset index<11/\typeFieldOffset index<>3/\typeFieldOffset index<>4.
Proof. intros Bound Different;do 11(destruct index as[|index];[try lia;try(vm_compute;intuition lia)|]);lia. Qed.
End AguaLFrontInductiveTypeIdsValues.
