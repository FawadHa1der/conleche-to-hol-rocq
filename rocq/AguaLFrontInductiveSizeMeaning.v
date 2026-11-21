(** Every typed field slot lies in the exact original object allocation;
    optional scalars and list pairs include their second physical word. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words ScanTypes AguaLFrontInductiveSlotMeaning AguaLFrontInductiveSizeCode.
Import ListNotations X64Words ScanTypes AguaLFrontInductiveSlotMeaning AguaLFrontInductiveSizeCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveSizeMeaning.
Definition inductiveObjectSize kind:=match kind with
 |InductiveType=>11|InductiveConstructor=>10|InductiveRecursor=>11|InductiveRule=>3|InductiveBlock=>6 end.
Definition inductiveReaderWidth reader:=match reader with 1|2|3=>1|5|6|7=>2|_=>0 end.
Theorem ind_size_meaning kind:
 indSizeValue(W(Z.of_nat(inductiveObjectCode kind)))=W(Z.of_nat(inductiveObjectSize kind)).
Proof. destruct kind;vm_compute;reflexivity. Qed.
Theorem inductive_slot_fits kind key:
 let '(reader,offset,element):=inductiveSlot kind key in
 offset+inductiveReaderWidth reader<=inductiveObjectSize kind.
Proof. destruct kind,key;vm_compute;auto with arith. Qed.
End AguaLFrontInductiveSizeMeaning.
Print Assumptions AguaLFrontInductiveSizeMeaning.inductive_slot_fits.
