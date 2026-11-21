(** Exact strict-source recursor scalar slots, record setters, seen masks,
    and their original physical dispatch offsets. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words ScanTypes Scan ScanCursorObject ScanCursorObjectReaders ScanCursorResult ScanCursorIndRec
 AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSourceSlots.
Definition recNaturalIndex(key:Key):option nat:=match key with
 |kName=>Some 4|kNumIndices=>Some 5|kNumMinors=>Some 6|kNumMotives=>Some 7|kNumParams=>Some 8|kType=>Some 10|_=>None end.
Definition recNaturalOffset index:=match index with 4=>0|10=>2|_=>index end.
Definition recNaturalValue(record:IndRecRec)index:=match index with
 |4=>cvName(recCV record)|5=>recNumIndices record|6=>recNumMinors record|7=>recNumMotives record|8=>recNumParams record|_=>cvType(recCV record)end.
Definition recNaturalSet(record:IndRecRec)index value:=match index with
 |4=>Scan.set_recCV(Scan.set_cvName value(recCV record))record
 |5=>Scan.set_recNumIndices value record|6=>Scan.set_recNumMinors value record
 |7=>Scan.set_recNumMotives value record|8=>Scan.set_recNumParams value record
 |_=>Scan.set_recCV(Scan.set_cvType value(recCV record))record end.
Definition RecNaturalIndex index:=index=4\/index=5\/index=6\/index=7\/index=8\/index=10.
Definition recBooleanIndex(key:Key):option nat:=match key with kIsUnsafe=>Some 1|kK=>Some 2|_=>None end.
Definition recBooleanOffset index:=index+2.
Definition recBooleanValue(record:IndRecRec)index:=match index with 1=>recIsUnsafe record|_=>recK record end.
Definition recBooleanSet(record:IndRecRec)index value:=match index with 1=>Scan.set_recIsUnsafe value record|_=>Scan.set_recK value record end.
Theorem rec_natural_source_slot key index:recNaturalIndex key=Some index->
 ScanCursorIndRec.fields key=Some(ScanCursorObject.slotOf(2^index)ScanCursorObjectReaders.natural(fun value record=>recNaturalSet record index value)).
Proof. destruct key;cbn[recNaturalIndex];intro Equal;try discriminate;injection Equal as <-;reflexivity. Qed.
Theorem rec_boolean_source_slot key index:recBooleanIndex key=Some index->
 ScanCursorIndRec.fields key=Some(ScanCursorObject.slotOf(2^index)ScanCursorResult.scanBool(fun value record=>recBooleanSet record index value)).
Proof. destruct key;cbn[recBooleanIndex];intro Equal;try discriminate;injection Equal as <-;reflexivity. Qed.
Theorem rec_natural_dispatch key index:recNaturalIndex key=Some index->RecNaturalIndex index/\
 recNaturalOffset index<11/\
 indSlotValues(W 2)(W(Z.of_nat(keyCode key)))=[W 1;W(Z.of_nat(recNaturalOffset index));W 0].
Proof.
 destruct key;cbn[recNaturalIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[unfold RecNaturalIndex;tauto|split;[cbn[recNaturalOffset];lia|vm_compute;reflexivity]].
Qed.
Theorem rec_boolean_dispatch key index:recBooleanIndex key=Some index->(index=1\/index=2)/\recBooleanOffset index<11/\
 indSlotValues(W 2)(W(Z.of_nat(keyCode key)))=[W 2;W(Z.of_nat(recBooleanOffset index));W 0].
Proof.
 destruct key;cbn[recBooleanIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[tauto|split;[vm_compute;lia|vm_compute;reflexivity]].
Qed.
Theorem rec_natural_set_value record index value:RecNaturalIndex index->recNaturalValue(recNaturalSet record index value)index=value.
Proof. intros[->|[->|[->|[->|[->| ->]]]]];reflexivity. Qed.
Theorem rec_boolean_set_value record index value:(index=1\/index=2)->recBooleanValue(recBooleanSet record index value)index=value.
Proof. intros[->| ->];reflexivity. Qed.
End AguaLFrontInductiveRecSourceSlots.
Print Assumptions AguaLFrontInductiveRecSourceSlots.rec_natural_dispatch.
