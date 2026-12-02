#!/usr/bin/env python3
"""Derive declaration and pin-array retention at the actual installer dispatch."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaCheckerSourceProgram AguaCheckerInstallStepPrefix AguaCheckerInstallEntryArrayFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_install_step_dispatch_frame fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step"[index;accumulator]s=Ok(values,final)->
 exists k dispatch returned actionFinal,
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"install_step_go"[index;accumulator]dispatch=Ok(returned,actionFinal)/\
 words(heap dispatch)(tier0 67)=words(heap s)(tier0 67)/\
 words(heap dispatch)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intro Run.
 destruct(checker_install_step_prefix fuel index accumulator s values final Run)
 as(k & countedValues & counted & flushedValues & flushed & scratchValues & opened & actionValues & actionFinal &
    Fuel & Count & Flush & Scratch & Action).
 destruct(checker_install_entry_arrays "tbl_cnt" k[](State(heap s)(localsInit[index;accumulator]))countedValues counted
  ltac:(left;reflexivity)Count)as[CountDecl CountPins].
 destruct(checker_install_entry_arrays "flush_caches" k[](setLocs counted[2%nat]countedValues)flushedValues flushed
  ltac:(right;left;reflexivity)Flush)as[FlushDecl FlushPins].
 destruct(checker_install_entry_arrays "scratch_enter" k[](setLocs flushed[6%nat]flushedValues)scratchValues opened
  ltac:(right;right;left;reflexivity)Scratch)as[ScratchDecl ScratchPins].
 cbn[heap setLocs setLoc]in CountDecl,CountPins,FlushDecl,FlushPins,ScratchDecl,ScratchPins.
 exists k,(setLocs opened[6%nat]scratchValues),actionValues,actionFinal.
 split;[exact Fuel|split;[exact Action|split]];cbn[heap setLocs setLoc].
 - rewrite ScratchDecl,FlushDecl;exact CountDecl.
 - rewrite ScratchPins,FlushPins;exact CountPins.
Qed.
Theorem checker_install_step_dispatch_pin_reads fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step"[index;accumulator]s=Ok(values,final)->
 exists k dispatch returned actionFinal,
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"install_step_go"[index;accumulator]dispatch=Ok(returned,actionFinal)/\
 (forall address,readWord(heap dispatch)(tier0 67)address=readWord(heap s)(tier0 67)address)/\
 (forall address,readWord(heap dispatch)(tier0 128)address=readWord(heap s)(tier0 128)address).
Proof.
 intro Run;destruct(checker_install_step_dispatch_frame fuel index accumulator s values final Run)
 as[k[dispatch[returned[actionFinal[Fuel[Action[Decl Pins]]]]]]].
 exists k,dispatch,returned,actionFinal;split;[exact Fuel|split;[exact Action|split]];
 intro address;unfold readWord;[rewrite Decl|rewrite Pins];reflexivity.
Qed.
Print Assumptions checker_install_step_dispatch_frame.
Print Assumptions checker_install_step_dispatch_pin_reads.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerInstallStepPrefixFrame.v').write_text(TEXT)
    print('Generated actual installer prefix frame; source-only, not compiled.')


if __name__ == '__main__':
    main()
