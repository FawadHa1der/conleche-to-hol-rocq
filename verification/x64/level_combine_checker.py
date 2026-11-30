#!/usr/bin/env python3
"""Bind complete source-level combining to the original checker routine."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelState AguaLFrontLevelMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombine
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode @PARTS@.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelState AguaLFrontLevelMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombine.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_level_combine_definition:AguaCheckerSourceFn@COMBINE@=exactLevelCombine.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_combine_lookup:lookup AguaCheckerSourceProgram "lv_comb"=Some exactLevelCombine.
Proof. rewrite <-checker_level_combine_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_combine fuel names levels s left right a b returned final:
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)right b->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_comb"[left;right]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Proof.
 intros State Left Right Run.
 destruct(level_combine AguaCheckerSourceProgram checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup fuel names levels s left right a b returned final State Left Right Run)
 as[Growth Result].
 split;[exact(@invoke_locals _ _ _ _ _ _ _ Run)|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Theorem checker_front_level_combine fuel names levels s left right a b returned final:
 NameLevelState names levels(heap s)->FrontLevelMeaning levels(heap s)left a->FrontLevelMeaning levels(heap s)right b->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_comb"[left;right]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Proof.
 intros State Left Right Run;exact(checker_level_combine fuel names levels s left right a b returned final State(runtime_level_from_front _ _ _ _ Left)(runtime_level_from_front _ _ _ _ Right)Run).
Qed.
Print Assumptions checker_level_combine.
Print Assumptions checker_front_level_combine.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='lv_comb')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@COMBINE@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelCombine.v').write_text(text)
 print('Generated original complete source-level combining routine.')
if __name__=='__main__':main()
