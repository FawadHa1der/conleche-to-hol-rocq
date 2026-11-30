#!/usr/bin/env python3
"""Bind original parameter cases to the explicit comparison induction interface."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelSubstContract AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAt AguaLLevelCases
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine AguaCheckerLevelSimplify AguaCheckerLevelSubst @PARTS@.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelSubstContract AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAt AguaLLevelCases.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_level_cases_at_definition:AguaCheckerSourceFn@CASES_AT@=exactLevelCasesAt.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_cases_at_lookup:lookup AguaCheckerSourceProgram "lv_cases_at"=Some exactLevelCasesAt.
Proof. rewrite <-checker_level_cases_at_definition;vm_compute;reflexivity. Qed.
Theorem checker_level_cases_definition:AguaCheckerSourceFn@CASES@=exactLevelCases.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_cases_lookup:lookup AguaCheckerSourceProgram "lv_cases"=Some exactLevelCases.
Proof. rewrite <-checker_level_cases_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_cases_at fuel names levels s budget parameter input zero replacement value name result returned final:
 LevelLeqZeroBelow AguaCheckerSourceProgram fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->RuntimeLevelRead levels(heap s)replacement result->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_cases_at"[budget;parameter;input;zero;W 4294967296;replacement]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned(Syntax.Level_simplify(sourceSubst name result value)).
Proof.
 intros Below State Closed Input Zero Target Replacement Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_cases_at AguaCheckerSourceProgram fuel names levels s budget parameter input zero(W 4294967296)replacement value name result returned final
 checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_subst_lookup checker_level_subsimp_lookup checker_level_cases_at_lookup Below State Closed Input Zero Target Replacement eq_refl Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Theorem checker_level_cases fuel names levels s budget parameter input zero value name returned final:
 LevelLeqZeroBelow AguaCheckerSourceProgram fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_cases"[budget;parameter;input;zero;W 4294967296]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned value.
Proof.
 intros Below State Closed Input Zero Target Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_cases AguaCheckerSourceProgram fuel names levels s budget parameter input zero(W 4294967296)value name returned final
 checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_subst_lookup checker_level_subsimp_lookup checker_level_cases_at_lookup checker_level_cases_lookup Below State Closed Input Zero Target eq_refl Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Print Assumptions checker_level_cases_at.
Print Assumptions checker_level_cases.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={name:next(i for i,f in enumerate(functions)if f[0]==name) for name in ['lv_cases_at','lv_cases']}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({v//32 for v in indices.values()})))
 for name,index in indices.items():text=text.replace('@'+name[3:].upper()+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelCases.v').write_text(text)
 print('Generated original parameter case helpers with explicit comparison induction premises.')
if __name__=='__main__':main()
