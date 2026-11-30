#!/usr/bin/env python3
"""Bind original zero equivalence to the exact source acceptance criterion."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
from level_leq_zero_checker import LOOKUPS
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivZero
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine AguaCheckerLevelSimplify AguaCheckerLevelSubst AguaCheckerLevelDistribution AguaCheckerLevelCases AguaCheckerLevelIMax AguaCheckerLevelLeqZero AguaCheckerLevelEqualZero @PARTS@.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_level_equiv_definition:AguaCheckerSourceFn@EQUIV@=exactLevelEquiv.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_equiv_lookup:lookup AguaCheckerSourceProgram "lv_equiv"=Some exactLevelEquiv.
Proof. rewrite <-checker_level_equiv_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_equiv_zero fuel names levels s input zero value returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_equiv"[input;zero]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelEquivZeroReply returned value.
Proof.
 intros State Closed Input Zero Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(level_equiv_zero AguaCheckerSourceProgram fuel names levels s input zero value returned final @LOOKUPS@ checker_level_equal_lookup checker_level_equiv_lookup State Closed Input Zero Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Theorem checker_level_equiv_zero_exact fuel names levels s input zero value returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_equiv"[input;zero]s=Ok(returned,final)->
 (returned=[W 2]<->UniverseCompare.isEquiv value Syntax.LZero=Some true).
Proof.
 intros State Closed Input Zero Run.
 destruct(checker_level_equiv_zero fuel names levels s input zero value returned final State Closed Input Zero Run)as[Locals[Growth[After[reply[Values Exact]]]]].
 rewrite Values;split.
 - intro Accepted;injection Accepted as Accepted;apply(proj1 Exact);exact Accepted.
 - intro Source;rewrite(proj2 Exact Source);reflexivity.
Qed.
Print Assumptions checker_level_equiv_zero.
Print Assumptions checker_level_equiv_zero_exact.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='lv_equiv')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@EQUIV@',f'{index:04d}').replace('@LOOKUPS@',LOOKUPS)
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelEquivZero.v').write_text(text)
 print('Generated exact original zero-equivalence acceptance endpoints.')
if __name__=='__main__':main()
