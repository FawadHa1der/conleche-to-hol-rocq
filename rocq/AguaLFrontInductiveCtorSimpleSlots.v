(** The constructor unsafe and parameter fields use their exact strict
    source slots and original one-word physical locations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words ScanTypes Scan ScanCursorObject ScanCursorResult ScanCursorNatList ScanCursorIndCtor
 AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSimpleSlots.
Definition ctorBooleanIndex(key:Key):option nat:=match key with kIsUnsafe=>Some 2|_=>None end.
Definition ctorBooleanOffset(index:nat):nat:=3.
Theorem ctor_boolean_dispatch key index:ctorBooleanIndex key=Some index->index=2/\ctorBooleanOffset index<10/\
 indSlotValues(W 1)(W(Z.of_nat(keyCode key)))=[W 2;W 3;W 0].
Proof. destruct key;cbn[ctorBooleanIndex];intro Equal;try discriminate;injection Equal as <-;split;[reflexivity|split;[unfold ctorBooleanOffset;lia|vm_compute;reflexivity]]. Qed.
Theorem ctor_boolean_source_slot:ScanCursorIndCtor.fields kIsUnsafe=Some(ScanCursorObject.slotOf 4 ScanCursorResult.scanBool Scan.set_ctorIsUnsafe).
Proof. reflexivity. Qed.
Definition ctorParametersSet(record:IndCtorRec)values:=Scan.set_ctorCV(Scan.set_cvLevelParams values(ctorCV record))record.
Theorem ctor_parameters_source_slot:ScanCursorIndCtor.fields kLevelParams=
 Some(ScanCursorObject.slotOf 8 ScanCursorNatList.scanNatList(fun values record=>ctorParametersSet record values)).
Proof. reflexivity. Qed.
Theorem ctor_parameters_dispatch:indSlotValues(W 1)(W(Z.of_nat(keyCode kLevelParams)))=[W 3;W 1;W 0].
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontInductiveCtorSimpleSlots.
