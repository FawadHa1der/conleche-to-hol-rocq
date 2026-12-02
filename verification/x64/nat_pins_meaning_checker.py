#!/usr/bin/env python3
"""Relate all twenty-one exact reserved pin cells to source Nat/Bool names."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    indices = list(range(14, 29)) + [1, 2, 3, 30, 31, 29]
    names = ['natPredName', 'natAddName', 'natSubName', 'natMulName', 'natPowName',
             'natBeqName', 'natBleName', 'natDivName', 'natModName', 'natGcdName',
             'natLandName', 'natLorName', 'natXorName', 'natShiftLeftName', 'natShiftRightName',
             'natName', 'natZeroName', 'natSuccName', 'boolTrueName', 'boolFalseName', 'boolName']
    text = r'''From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax CoreNative X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLRomNamePins AguaLRomNamesPins AguaLRomNamesAt AguaLNatPinsA AguaLNatPinsB AguaLNatPinsC
 AguaLNatPinsVector AguaCheckerReservedNameValues.
Import ListNotations CoreNative X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLRomNamePins AguaLRomNamesPins AguaLRomNamesAt.
Unset Implicit Arguments.
'''
    text += 'Definition checkerNatPinNames:list Syntax.Name:=[' + ';'.join(names) + '].\n'
    text += r'''Theorem checker_nat_pin_values m:
 NamesPinned m(W 1)checkerReservedPrimaryNames->
 Forall2(FrontNameMeaning m)(AguaLNatPinsVector.pinValues m)checkerNatPinNames.
Proof.
 intro Pins;unfold AguaLNatPinsVector.pinValues,AguaLNatPinsA.pinValues,AguaLNatPinsB.pinValues,AguaLNatPinsC.pinValues,checkerNatPinNames;cbn[app].
'''
    for index, name in zip(indices, names):
        text += f' constructor;[exact(at_position m(W 1)checkerReservedPrimaryNames {index}%nat {name} Pins ltac:(vm_compute;reflexivity))|].\n'
    text += ' constructor.\nQed.\nPrint Assumptions checker_nat_pin_values.\n'
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatPinValues.v').write_text(text)
    named = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaNameStores
 AguaLIwAlloc AguaLPinVectorWrites AguaLNatPinsVector AguaLPinVectorMeaning AguaLRomNamesPins
 AguaLHoistFrame AguaLHoistNamesFrame AguaLHoistPinNamesFrame
 AguaCheckerNatPins AguaCheckerNatPinValues AguaCheckerReservedNameValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaNameStores
 AguaLIwAlloc AguaLPinVectorWrites AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_nat_pins_named graph fuel s values final:
 NameStores graph(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins"[]s=Ok(values,final)->
 exists base,values=[base]/\locals final=locals s/\
 NamedVector(heap final)base checkerNatPinNames/\HoistFrame(heap s)(heap final)/\
 NameStores graph(heap final)/\NamesPinned(heap final)(W 1)checkerReservedPrimaryNames/\
 readWord(heap final)(tier0 1)(W 200)=add base(W 21).
Proof.
 intros Stores Pins Run;destruct(checker_nat_pins_vector fuel s values final Run)
  as(base & Values & Locals & Base & Room & NoWrap & Written & Reads & Top & Prefix & Frame).
 assert(Preserved:words(heap final)(tier0 128)=words(heap s)(tier0 128)).
 { rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 128)Written ltac:(discriminate)).
   unfold iwAllocMemory;apply words_set64_other;discriminate. }
 exists base;split;[exact Values|split;[exact Locals|split]].
 - exact(observed graph(heap s)(heap final)base(AguaLNatPinsVector.pinValues(heap s))checkerNatPinNames
    Stores Frame(checker_nat_pin_values(heap s)Pins)Reads).
 - split;[exact Frame|split;[exact(AguaLHoistNamesFrame.stores graph(heap s)(heap final)Frame Stores)|split]].
   + exact(AguaLHoistPinNamesFrame.ordered graph(heap s)(heap final)(W 1)checkerReservedPrimaryNames Stores Frame Preserved Pins).
   + exact Top.
Qed.
Print Assumptions checker_nat_pins_named.
'''
    (args.output / 'AguaCheckerNatPinsNamed.v').write_text(named)
    print('Generated the exact twenty-one source-name meanings of actual reserved pins.')


if __name__ == '__main__':
    main()
