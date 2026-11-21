(** Constructor source slots distinguish ordinary cardinalities from the
    optional cidx/induct flag/value pairs in the original physical layout. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words ScanTypes Scan ScanCursorObject ScanCursorObjectReaders ScanCursorResult ScanCursorIndCtor
 AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSourceSlots.
Definition ctorNaturalIndex(key:Key):option nat:=match key with
 |kName=>Some 4|kNumFields=>Some 5|kNumParams=>Some 6|kType=>Some 7|_=>None end.
Definition ctorNaturalOffset index:=match index with 4=>0|5=>4|6=>5|_=>2 end.
Definition CtorNaturalIndex index:=index=4\/index=5\/index=6\/index=7.
Definition ctorNaturalSet(record:IndCtorRec)index value:=match index with
 |4=>Scan.set_ctorCV(Scan.set_cvName value(ctorCV record))record
 |5=>Scan.set_ctorNumFields value record|6=>Scan.set_ctorNumParams value record
 |_=>Scan.set_ctorCV(Scan.set_cvType value(ctorCV record))record end.
Definition ctorOptionalIndex(key:Key):option nat:=match key with kCidx=>Some 0|kInduct=>Some 1|_=>None end.
Definition ctorOptionalOffset index:=match index with 0=>6|_=>8 end.
Definition ctorOptionalSet(record:IndCtorRec)index value:=match index with
 |0=>Scan.set_ctorCidx(Some value)record|_=>Scan.set_ctorInduct(Some value)record end.
Theorem ctor_natural_source_slot key index:ctorNaturalIndex key=Some index->
 ScanCursorIndCtor.fields key=Some(ScanCursorObject.slotOf(2^index)ScanCursorObjectReaders.natural(fun value record=>ctorNaturalSet record index value)).
Proof. destruct key;cbn[ctorNaturalIndex];intro Equal;try discriminate;injection Equal as <-;reflexivity. Qed.
Theorem ctor_optional_source_slot key index:ctorOptionalIndex key=Some index->
 ScanCursorIndCtor.fields key=Some(ScanCursorObject.slotOf(2^index)ScanCursorObjectReaders.natural(fun value record=>ctorOptionalSet record index value)).
Proof. destruct key;cbn[ctorOptionalIndex];intro Equal;try discriminate;injection Equal as <-;reflexivity. Qed.
Theorem ctor_natural_dispatch key index:ctorNaturalIndex key=Some index->CtorNaturalIndex index/\ctorNaturalOffset index<6/\
 indSlotValues(W 1)(W(Z.of_nat(keyCode key)))=[W 1;W(Z.of_nat(ctorNaturalOffset index));W 0].
Proof.
 destruct key;cbn[ctorNaturalIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[unfold CtorNaturalIndex;tauto|split;[cbn[ctorNaturalOffset];lia|vm_compute;reflexivity]].
Qed.
Theorem ctor_optional_dispatch key index:ctorOptionalIndex key=Some index->index<2/\
 indSlotValues(W 1)(W(Z.of_nat(keyCode key)))=[W 6;W(Z.of_nat(ctorOptionalOffset index));W 0].
Proof. destruct key;cbn[ctorOptionalIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[lia|vm_compute;reflexivity]. Qed.
End AguaLFrontInductiveCtorSourceSlots.
Print Assumptions AguaLFrontInductiveCtorSourceSlots.ctor_optional_dispatch.
