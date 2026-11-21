(** Exact source type-object scalar slots, seen masks and original physical
    dispatch offsets, retaining all CV and inductive cardinality metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words ScanTypes Scan ScanCursorObject ScanCursorObjectReaders ScanCursorResult ScanCursorIndType
 AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSourceSlots.
Definition typeNaturalIndex(key:Key):option nat:=match key with
 |kName=>Some 6|kNumIndices=>Some 7|kNumNested=>Some 8|kNumParams=>Some 9|kType=>Some 10|_=>None end.
Definition typeNaturalOffset index:=match index with 6=>0|10=>2|_=>Datatypes.S index end.
Definition typeNaturalValue(record:IndTypeRec)index:=match index with
 |6=>cvName(typeCV record)|7=>typeNumIndices record|8=>typeNumNested record|9=>typeNumParams record|_=>cvType(typeCV record)end.
Definition typeNaturalSet(record:IndTypeRec)index value:=match index with
 |6=>Scan.set_typeCV(Scan.set_cvName value(typeCV record))record
 |7=>Scan.set_typeNumIndices value record|8=>Scan.set_typeNumNested value record|9=>Scan.set_typeNumParams value record
 |_=>Scan.set_typeCV(Scan.set_cvType value(typeCV record))record end.
Definition TypeNaturalIndex index:=index=6\/index=7\/index=8\/index=9\/index=10.
Definition typeBooleanIndex(key:Key):option nat:=match key with kIsRec=>Some 2|kIsReflexive=>Some 3|kIsUnsafe=>Some 4|_=>None end.
Definition typeBooleanOffset index:=index+3.
Definition typeBooleanValue(record:IndTypeRec)index:=match index with 2=>typeIsRec record|3=>typeIsReflexive record|_=>typeIsUnsafe record end.
Definition typeBooleanSet(record:IndTypeRec)index value:=match index with 2=>Scan.set_typeIsRec value record|3=>Scan.set_typeIsReflexive value record|_=>Scan.set_typeIsUnsafe value record end.
Theorem type_natural_source_slot key index:typeNaturalIndex key=Some index->
 ScanCursorIndType.fields key=Some(ScanCursorObject.slotOf(2^index)ScanCursorObjectReaders.natural(fun value record=>typeNaturalSet record index value)).
Proof. destruct key;cbn[typeNaturalIndex];intro Equal;try discriminate;injection Equal as <-;reflexivity. Qed.
Theorem type_boolean_source_slot key index:typeBooleanIndex key=Some index->
 ScanCursorIndType.fields key=Some(ScanCursorObject.slotOf(2^index)ScanCursorResult.scanBool(fun value record=>typeBooleanSet record index value)).
Proof. destruct key;cbn[typeBooleanIndex];intro Equal;try discriminate;injection Equal as <-;reflexivity. Qed.
Theorem type_natural_dispatch key index:typeNaturalIndex key=Some index->TypeNaturalIndex index/\
 typeNaturalOffset index<11/\indSlotValues(W 0)(W(Z.of_nat(keyCode key)))=[W 1;W(Z.of_nat(typeNaturalOffset index));W 0].
Proof.
 destruct key;cbn[typeNaturalIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[unfold TypeNaturalIndex;tauto|split;[cbn[typeNaturalOffset];lia|vm_compute;reflexivity]].
Qed.
Theorem type_boolean_dispatch key index:typeBooleanIndex key=Some index->(index=2\/index=3\/index=4)/\typeBooleanOffset index<11/\
 indSlotValues(W 0)(W(Z.of_nat(keyCode key)))=[W 2;W(Z.of_nat(typeBooleanOffset index));W 0].
Proof.
 destruct key;cbn[typeBooleanIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[tauto|split;[vm_compute;lia|vm_compute;reflexivity]].
Qed.
Theorem type_natural_set_value record index value:TypeNaturalIndex index->typeNaturalValue(typeNaturalSet record index value)index=value.
Proof. intros[->|[->|[->|[->| ->]]]];reflexivity. Qed.
Theorem type_boolean_set_value record index value:(index=2\/index=3\/index=4)->typeBooleanValue(typeBooleanSet record index value)index=value.
Proof. intros[->|[->| ->]];reflexivity. Qed.
End AguaLFrontInductiveTypeSourceSlots.
Print Assumptions AguaLFrontInductiveTypeSourceSlots.type_natural_dispatch.
