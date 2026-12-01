#!/usr/bin/env python3
"""Connect original reserved initialization to all67exactname meanings."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLRomNamesPins AguaLRomNamesPinnedFrame AguaLRomNamesModel
 AguaCheckerSourceProgram AguaCheckerPinStage AguaCheckerByteFrame AguaCheckerRomNamesPins
 AguaCheckerReservedNameValues AguaCheckerReservedNamesPrefix.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLRomNamesPins AguaLRomNamesPinnedFrame AguaLRomNamesModel.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub checkerPinROM checkerReservedAfterNames
 checkerReservedNameBytes checkerReservedPrimaryNames checkerReservedInductiveNames.
Theorem checker_reserved_names_meaning fuel names levels lists graph persistent scratch s values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 bytes(heap s)244=checkerPinROM++skipn(List.length checkerPinROM)(bytes(heap s)244)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_reserved_pins"[]s=Ok(values,final)->
 exists k names' mid signal last,
 fuel=Datatypes.S k/\values=retVal signal/\final=State(heap last)(locals s)/\
 NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap mid)handles nameHandles levelHandles st/\
 NamesPinned(heap mid)(W 1)checkerReservedPrimaryNames/\
 NamesPinned(heap mid)(W 55)checkerReservedInductiveNames/\
 (forall array,bytes(heap mid)array=bytes(heap s)array)/\locals mid 0=W 1600/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerReservedAfterNames mid=Ok(signal,last).
Proof.
 intros Before Input Run.
 destruct(checker_reserved_name_prefix(bytes(heap s)244)Input)as[tail Prefix].
 destruct(checker_reserved_names_prefix fuel s values final Run)
 as(k & firstValues & firstAfter & secondValues & secondAfter & signal & last & Fuel & Room & First & Second & Tail & Values & Final).
 destruct(checker_rom_names_pins k names levels lists graph persistent scratch(State(heap s)(localsInit[]))(W 0)(W 51)(W 1)
 firstValues firstAfter handles nameHandles levelHandles st Before ltac:(unfold PinRange;vm_compute;reflexivity)First)
 as(names1 & primary & next & FirstValues & FirstViews & FirstState & FirstDecode & FirstPins & FirstBelow).
 destruct(checker_reserved_primary_identify(bytes(heap s)244)tail k primary next Prefix FirstDecode)as[Primary Next].
 subst primary next firstValues;cbn[hd]in Second.
 pose proof(@checker_source_byte_frame k "rom_names_to"[W 0;W 51;W 1](State(heap s)(localsInit[]))[W 1245]firstAfter First)as FirstBytes.
 destruct(checker_rom_names_pins k names1 levels lists graph persistent scratch(setLocs firstAfter[0%nat][W 1245])(W 1245)(W 16)(W 55)
 secondValues secondAfter handles nameHandles levelHandles st FirstState ltac:(unfold PinRange;vm_compute;reflexivity)Second)
 as(names2 & inductiveNames & ending & SecondValues & SecondViews & SecondState & SecondDecode & SecondPins & SecondBelow).
 change(romNamesDecode k(bytes(heap firstAfter)244)(W 1245)(W 16)=Some(inductiveNames,ending))in SecondDecode.
 rewrite FirstBytes in SecondDecode.
 destruct(checker_reserved_inductive_identify(bytes(heap s)244)tail k inductiveNames ending Prefix SecondDecode)as[InductiveNames Ending].
 subst inductiveNames ending secondValues.
 pose proof(@checker_source_byte_frame k "rom_names_to"[W 1245;W 16;W 55](setLocs firstAfter[0%nat][W 1245])[W 1600]secondAfter Second)as SecondBytes.
 exists k,names2,(setLocs secondAfter[0%nat][W 1600]),signal,last.
 split;[exact Fuel|split;[exact Values|split;[exact Final|split]]].
 - intros h node Old;apply SecondViews,FirstViews;exact Old.
 - split;[exact SecondState|split].
   + exact(names_pinned_below(heap firstAfter)(heap secondAfter)(W 1)checkerReservedPrimaryNames(W 55)
     ltac:(change(1+51<=55)%Z;lia)SecondBelow FirstPins).
   + split;[exact SecondPins|split].
     * intro array;rewrite SecondBytes,FirstBytes;reflexivity.
     * split;[reflexivity|exact Tail].
Qed.
Print Assumptions checker_reserved_names_meaning.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNamesMeaning.v').write_text(TEXT)
 print('Generated all67reservedname meanings after both original initialization calls.')
if __name__=='__main__':main()
