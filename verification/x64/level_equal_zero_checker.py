#!/usr/bin/env python3
"""Bind original structural zero equality and normalized zero decision."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelStores
 AguaLRuntimeLevelMeaning AguaLLevelEqualCode AguaLLevelEqualSame AguaLLevelZeroMeaning AguaLLevelEqualZero AguaLLevelZeroDecision
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine AguaCheckerLevelSimplify @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelStores
 AguaLRuntimeLevelMeaning AguaLLevelEqualCode AguaLLevelEqualSame AguaLLevelZeroMeaning AguaLLevelEqualZero AguaLLevelZeroDecision.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_level_equal_definition:AguaCheckerSourceFn@EQUAL@=exactLevelEqual.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_equal_lookup:lookup AguaCheckerSourceProgram "lv_eq"=Some exactLevelEqual.
Proof. rewrite <-checker_level_equal_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_equal_same fuel s handle returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_eq"[handle;handle]s=Ok(returned,final)->
 final=s/\returned=[W 1].
Proof. apply level_equal_same;exact checker_level_equal_lookup. Qed.
Theorem checker_level_equal_zero fuel levels s left right value returned final:
 LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)left value->RuntimeLevelRead levels(heap s)right Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_eq"[left;right]s=Ok(returned,final)->
 final=s/\returned=[zeroReply value].
Proof. apply level_equal_zero;[exact checker_level_node_lookup|exact checker_level_equal_lookup]. Qed.
Theorem checker_level_zero_decision simplifyFuel equalFuel names levels s input zero value simplified after returned final:
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram simplifyFuel)"lv_simp"[input]s=Ok([simplified],after)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram equalFuel)"lv_eq"[simplified;zero]after=Ok(returned,final)->
 final=after/\returned=[zeroReply(Syntax.Level_simplify value)]/\(returned=[W 1]<->UniverseCompare.isEquiv value Syntax.LZero=Some true).
Proof.
 intros State Input Zero Simplify Equal.
 exact(level_zero_decision AguaCheckerSourceProgram simplifyFuel equalFuel names levels s input zero value simplified after returned final
 checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_equal_lookup State Input Zero Simplify Equal).
Qed.
Print Assumptions checker_level_equal_same.
Print Assumptions checker_level_equal_zero.
Print Assumptions checker_level_zero_decision.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='lv_eq')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@EQUAL@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelEqualZero.v').write_text(text)
 print('Generated original structural zero equality and normalized decision.')
if __name__=='__main__':main()
