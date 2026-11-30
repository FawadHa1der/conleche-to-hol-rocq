#!/usr/bin/env python3
"""Bind actual imax helpers against zero under explicit comparison induction."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaLevelStores
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxRightZero AguaLLevelIMaxLeft AguaLLevelIMax
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine AguaCheckerLevelSimplify AguaCheckerLevelSubst AguaCheckerLevelDistribution AguaCheckerLevelCases @PARTS@.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaLevelStores
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxRightZero AguaLLevelIMaxLeft AguaLLevelIMax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_level_imax_right_definition:AguaCheckerSourceFn@IMAX_R@=exactLevelIMaxRight.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_imax_right_lookup:lookup AguaCheckerSourceProgram "lv_imax_r"=Some exactLevelIMaxRight.
Proof. rewrite <-checker_level_imax_right_definition;vm_compute;reflexivity. Qed.
Theorem checker_level_imax_left_definition:AguaCheckerSourceFn@IMAX_L@=exactLevelIMaxLeft.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_imax_left_lookup:lookup AguaCheckerSourceProgram "lv_imax_l"=Some exactLevelIMaxLeft.
Proof. rewrite <-checker_level_imax_left_definition;vm_compute;reflexivity. Qed.
Theorem checker_level_imax_definition:AguaCheckerSourceFn@IMAX@=exactLevelIMax.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_imax_lookup:lookup AguaCheckerSourceProgram "lv_imax"=Some exactLevelIMax.
Proof. rewrite <-checker_level_imax_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_imax_right_zero fuel levels s budget input zero offset returned final:
 LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_imax_r"[budget;input;zero;offset]s=Ok(returned,final)->final=s/\returned=[W 0].
Proof. apply level_imax_right_zero;[exact checker_level_node_lookup|exact checker_level_imax_right_lookup]. Qed.
Theorem checker_level_imax_left_zero fuel names levels s budget input zero value returned final:
 LevelLeqZeroBelow AguaCheckerSourceProgram fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_imax_l"[budget;input;zero;W 4294967296]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned value.
Proof.
 intros Below State Closed Input Zero Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_imax_left_zero AguaCheckerSourceProgram fuel names levels s budget input zero(W 4294967296)value returned final
 checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_dist1_lookup checker_level_dist2_lookup checker_level_imax_right_lookup checker_level_imax_left_lookup Below State Closed Input Zero eq_refl Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Theorem checker_level_imax_zero fuel names levels s budget input zero value returned final:
 LevelLeqZeroBelow AguaCheckerSourceProgram fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_imax"[budget;input;zero;W 4294967296]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned value.
Proof.
 intros Below State Closed Input Zero Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_imax_zero AguaCheckerSourceProgram fuel names levels s budget input zero(W 4294967296)value returned final
 checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_subst_lookup checker_level_subsimp_lookup checker_level_cases_at_lookup checker_level_cases_lookup checker_level_dist1_lookup checker_level_dist2_lookup checker_level_imax_right_lookup checker_level_imax_left_lookup checker_level_imax_lookup Below State Closed Input Zero eq_refl Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Print Assumptions checker_level_imax_right_zero.
Print Assumptions checker_level_imax_left_zero.
Print Assumptions checker_level_imax_zero.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={name:next(i for i,f in enumerate(functions)if f[0]==name) for name in ['lv_imax_r','lv_imax_l','lv_imax']}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({v//32 for v in indices.values()})))
 for name,index in indices.items():text=text.replace('@'+name[3:].upper()+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelIMax.v').write_text(text)
 print('Generated original imax helpers with explicit comparison induction premises.')
if __name__=='__main__':main()
