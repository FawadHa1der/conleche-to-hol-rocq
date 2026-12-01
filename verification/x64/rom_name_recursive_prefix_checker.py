#!/usr/bin/env python3
"""Expose the original recursive parent call and actual checked ROM word read."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState
 AguaLRomNameCode AguaLRomNameEntry AguaLRomNameControl AguaLRomNamePrepared
 AguaCheckerSourceProgram AguaCheckerRomNameDefinition AguaCheckerRomU64Reader.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState
 AguaLRomNameCode AguaLRomNameEntry AguaLRomNameControl AguaLRomNamePrepared.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add romNameDispatch.
Theorem checker_rom_name_recursive_prefix fuel s start tag values final:
 ld8(heap s)244 start=Ok tag->eqb tag(W 0)=false->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_name"[start]s=Ok(values,final)->
 exists k childValues childAfter payload signal last,
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"rom_name"[add start(W 1)]
 (romNameEntered s start tag)=Ok(childValues,childAfter)/\
 locals childAfter=locals(romNameEntered s start tag)/\
 ld8x8(heap childAfter)(ArrBytes 244)(hd(W 0)(tl childValues))=Ok payload/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(romNameDispatch "rom_put" "intern_nstr" "intern_nnum")
 (romNamePrepared childAfter childValues payload)=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Tag Nonzero Run.
 destruct(rom_name_entry AguaCheckerSourceProgram "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 fuel s start values final checker_rom_name_lookup Run)as[k[readTag[signal[last[Fuel[Read[Tail[Values Final]]]]]]]].
 rewrite Tag in Read;injection Read as Same;subst readTag.
 pose proof(rom_name_tail_nonzero AguaCheckerSourceProgram k "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 (romNameEntered s start tag)signal last Nonzero Tail)as ParentRun.
 destruct(rom_name_parent_step AguaCheckerSourceProgram k "rom_name" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 (romNameEntered s start tag)signal last ParentRun)as[childValues[childAfter[wordValues[wordAfter[Child[Word Dispatch]]]]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Child)as Locals.
 destruct(checker_rom_u64_reader k(setLocs childAfter[2%nat;3%nat]childValues)
 (locals(setLocs childAfter[2%nat;3%nat]childValues)3)wordValues wordAfter Word)
 as[WordState[payload WordValuesRead]].
 destruct WordValuesRead as[WordValues Payload];subst wordValues wordAfter.
 exists k,childValues,childAfter,payload,signal,last.
 split;[exact Fuel|split;[exact Child|split;[exact Locals|split;[exact Payload|split;[exact Dispatch|exact(conj Values Final)]]]]].
Qed.
Print Assumptions checker_rom_name_recursive_prefix.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameRecursivePrefix.v').write_text(TEXT)
 print('Generated original recursive parent and checked word-reader prefix.')
if __name__=='__main__':main()
