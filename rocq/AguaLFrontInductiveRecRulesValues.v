(** The strict source rules setter changes only its nested rule metadata;
    all other source fields live outside the two published rule cells. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Scan AguaLFrontInductiveRecStored.
Import ListNotations ScanTypes AguaLFrontInductiveRecStored.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecRulesValues.
Theorem rec_rules_field_value record values:recFieldValue(Scan.set_recRules values record)9=RecRules values.
Proof. reflexivity. Qed.
Theorem rec_rules_field_other record values index:index<11->index<>9->
 recFieldValue(Scan.set_recRules values record)index=recFieldValue record index.
Proof. intros Bound Different;do 11(destruct index as[|index];[try reflexivity;try congruence|]);lia. Qed.
Theorem rec_rules_offset_other index:0<index<11->index<>9->recFieldOffset index<9.
Proof. intros Bound Different;do 11(destruct index as[|index];[try lia;try(vm_compute;lia)|]);lia. Qed.
End AguaLFrontInductiveRecRulesValues.
