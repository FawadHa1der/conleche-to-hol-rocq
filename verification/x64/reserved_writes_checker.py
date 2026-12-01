#!/usr/bin/env python3
"""Derive every final reserved-vector write and physical semantic readback from the original code."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameLevelState
 AguaLArenaUniverseListSyntax AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontLowArrayState
 AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable AguaLRomNamesPins
 AguaLReservedPinWrites AguaLReservedPinReadback AguaLReservedPinFrame AguaLReservedLowMeanings
 AguaCheckerSourceProgram AguaCheckerReservedTailCalls.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameLevelState
 AguaLArenaUniverseListSyntax AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontLowArrayState
 AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable AguaLRomNamesPins
 AguaLReservedPinWrites AguaLReservedPinReadback AguaLReservedPinFrame AguaLReservedLowMeanings.
Unset Implicit Arguments.
Theorem checker_reserved_pin_writes_code:checkerReservedPinWrites=reservedPinWrites.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerReservedPinWrites reservedPinHeap.
Theorem checker_reserved_writes names levels lists graph persistent scratch fuel s signal final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 (forall nf lf,denoteMemoryUniverseList levels(heap s)nf lf(locals s 1)=Some[])->
 FrontLevelMeaning levels(heap s)(locals s 2)Syntax.LZero->
 (exists nf lf,FullMemoryExprMeaning levels graph(heap s)nf lf(locals s 4)(Syntax.ESort(Syntax.LSucc Syntax.LZero)))->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerReservedPinWrites s=Ok(signal,final)->
 signal=Returned[W 0]/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 (forall nf lf,denoteMemoryUniverseList levels(heap final)nf lf(readWord(heap final)(tier0 128)(W 52))=Some[])/\
 FrontLevelMeaning levels(heap final)(readWord(heap final)(tier0 128)(W 53))Syntax.LZero/\
 (exists nf lf,FullMemoryExprMeaning levels graph(heap final)nf lf(readWord(heap final)(tier0 128)(W 54))(Syntax.ESort(Syntax.LSucc Syntax.LZero)))/\
 readWord(heap final)(tier0 128)(W 0)=W 1/\
 (forall base values,ReservedNameSlotsSafe base(List.length values)->NamesPinned(heap s)base values->NamesPinned(heap final)base values).
Proof.
 intros Before Empty Zero(nf & lf & Sort)Run;rewrite checker_reserved_pin_writes_code in Run.
 destruct(reserved_pin_writes AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)s signal final Run)
 as(Signal & Final & ListRoom & ZeroRoom & SortRoom & FlagRoom);subst final.
 pose proof(reserved_pin_low_arrays(heap s)(locals s 1)(locals s 2)(locals s 4))as Frame.
 pose proof(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before))as Shared.
 split;[exact Signal|split].
 - exact(low_array_source names levels lists graph persistent scratch(heap s)_ handles nameHandles levelHandles st Before Frame).
 - split.
   + cbn[heap];rewrite(reserved_pin_list _ _ _ _ ListRoom).
     exact(reserved_low_empty names levels lists graph persistent scratch(heap s)_ handles nameHandles levelHandles st(locals s 1)Before Frame(Empty 0%nat 0%nat)).
   + split.
     * cbn[heap];rewrite(reserved_pin_zero _ _ _ _ ZeroRoom).
       exact(reserved_low_level names levels(heap s)_(locals s 2)Syntax.LZero Shared Frame Zero).
     * split.
       -- exists nf,lf;cbn[heap];rewrite(reserved_pin_sort _ _ _ _ SortRoom).
          exact(reserved_low_expression names levels lists graph persistent scratch(heap s)_ handles nameHandles levelHandles st nf lf(locals s 4)_ Before Frame Sort).
       -- split;[exact(reserved_pin_flag _ _ _ _ FlagRoom)|].
          intros base values Safe Pinned;exact(reserved_names_frame names levels(heap s)(locals s 1)(locals s 2)(locals s 4)base values Shared Safe Pinned).
Qed.
Print Assumptions checker_reserved_writes.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedWrites.v').write_text(TEXT)
 print('Generated exact final reserved writes with physical meanings and name-range retention.')
if __name__=='__main__':main()
