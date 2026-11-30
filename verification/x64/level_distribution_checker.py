#!/usr/bin/env python3
"""Bind exact original level distribution helpers to finite runtime meanings."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelState
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelDistributionCode AguaLLevelDistributionNested AguaLLevelDistribution AguaLLevelZeroSemantics
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine AguaCheckerLevelSimplify @PARTS@.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelState
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelDistributionCode AguaLLevelDistributionNested AguaLLevelDistribution AguaLLevelZeroSemantics.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_level_dist1_definition:AguaCheckerSourceFn@DIST1@=exactLevelDist1.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_dist1_lookup:lookup AguaCheckerSourceProgram "lv_dist1"=Some exactLevelDist1.
Proof. rewrite <-checker_level_dist1_definition;vm_compute;reflexivity. Qed.
Theorem checker_level_dist2_definition:AguaCheckerSourceFn@DIST2@=exactLevelDist2.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_dist2_lookup:lookup AguaCheckerSourceProgram "lv_dist2"=Some exactLevelDist2.
Proof. rewrite <-checker_level_dist2_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_dist1 fuel names levels s left middle right a b c returned final:
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)middle b->RuntimeLevelRead levels(heap s)right c->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_dist1"[left;middle;right]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LMax(Syntax.LIMax a b)c).
Proof.
 intros State A B C Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_dist1 AguaCheckerSourceProgram fuel names levels s left middle right a b c returned final checker_temporary_level_allocate_lookup checker_level_dist1_lookup State A B C Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Theorem checker_level_dist2 fuel names levels s left middle right a b c returned final:
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)middle b->RuntimeLevelRead levels(heap s)right c->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_dist2"[left;middle;right]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a b)(Syntax.LIMax a c))).
Proof.
 intros State A B C Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_dist2 AguaCheckerSourceProgram fuel names levels s left middle right a b c returned final checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_dist2_lookup State A B C Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Print Assumptions checker_level_dist1.
Print Assumptions checker_level_dist2.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={name:next(i for i,f in enumerate(functions)if f[0]==name) for name in ['lv_dist1','lv_dist2']}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({v//32 for v in indices.values()})))
 for name,index in indices.items():text=text.replace('@'+name[3:].upper()+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelDistribution.v').write_text(text)
 print('Generated exact original level distribution helpers.')
if __name__=='__main__':main()
