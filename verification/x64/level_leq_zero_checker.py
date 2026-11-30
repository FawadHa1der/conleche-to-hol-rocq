#!/usr/bin/env python3
"""Bind complete actual comparison-to-zero soundness with closed recursive premises."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
LOOKUPS='checker_level_node_lookup checker_temporary_level_allocate_lookup checker_level_combine_lookup checker_level_simplify_lookup checker_level_subst_lookup checker_level_subsimp_lookup checker_level_cases_at_lookup checker_level_cases_lookup checker_level_dist1_lookup checker_level_dist2_lookup checker_level_imax_right_lookup checker_level_imax_left_lookup checker_level_imax_lookup checker_level_leq_lookup checker_level_rest_lookup'
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelLeqCode AguaLLevelRest AguaLLevelLeqZero
 AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine AguaCheckerLevelSimplify AguaCheckerLevelSubst AguaCheckerLevelDistribution AguaCheckerLevelCases AguaCheckerLevelIMax @PARTS@.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelLeqCode AguaLLevelRest AguaLLevelLeqZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_level_rest_definition:AguaCheckerSourceFn@REST@=exactLevelRest.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_rest_lookup:lookup AguaCheckerSourceProgram "lv_rest"=Some exactLevelRest.
Proof. rewrite <-checker_level_rest_definition;vm_compute;reflexivity. Qed.
Theorem checker_level_leq_definition:AguaCheckerSourceFn@LEQ@=exactLevelLeq.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_leq_lookup:lookup AguaCheckerSourceProgram "lv_leq"=Some exactLevelLeq.
Proof. rewrite <-checker_level_leq_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_level_leq_contract fuel names levels:LevelLeqZeroContract AguaCheckerSourceProgram fuel names levels.
Proof. exact(level_leq_zero AguaCheckerSourceProgram @LOOKUPS@ fuel names levels). Qed.
Theorem checker_level_comparison_below bound names levels:LevelLeqZeroBelow AguaCheckerSourceProgram bound names levels.
Proof. exact(level_leq_zero_below AguaCheckerSourceProgram @LOOKUPS@ bound names levels). Qed.
Theorem checker_level_leq_zero fuel names levels s budget input zero value returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_leq"[budget;input;zero;W 4294967296]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned value.
Proof.
 intros State Closed Input Zero Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct(checker_level_leq_contract fuel names levels s budget input zero value returned final State Closed Input Zero Run)as[Growth Result].
 split;[exact Locals|split;[exact Growth|split;[exact(runtime_growth_shared _ _ _ _ State Growth)|exact Result]]].
Qed.
Theorem checker_level_leq_zero_accepted fuel names levels s budget input zero value final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_leq"[budget;input;zero;W 4294967296]s=Ok([W 2],final)->
 UniverseCompare.isEquiv value Syntax.LZero=Some true.
Proof.
 intros State Closed Input Zero Run.
 destruct(checker_level_leq_contract fuel names levels s budget input zero value[W 2]final State Closed Input Zero Run)as[Growth[reply[Values Sound]]].
 injection Values as Same;subst reply.
 apply(proj2(UniverseCompare.isEquiv_zero_iff value));apply(proj1(level_zero_characterization value));exact(Sound eq_refl).
Qed.
Theorem checker_level_rest_zero_closed fuel names levels s budget input zero value returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_rest"[budget;input;zero;W 4294967296]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros State Closed Input Zero Run.
 exact(level_rest_zero AguaCheckerSourceProgram fuel names levels s budget input zero(W 4294967296)value returned final @LOOKUPS@
 (checker_level_comparison_below fuel names levels)State Closed Input Zero eq_refl Run).
Qed.
Theorem checker_level_cases_zero_closed fuel names levels s budget parameter input zero value name returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_cases"[budget;parameter;input;zero;W 4294967296]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned value.
Proof.
 intros State Closed Input Zero Target Run.
 exact(checker_level_cases fuel names levels s budget parameter input zero value name returned final(checker_level_comparison_below fuel names levels)State Closed Input Zero Target Run).
Qed.
Theorem checker_level_imax_zero_closed fuel names levels s budget input zero value returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_imax"[budget;input;zero;W 4294967296]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\LevelZeroReply returned value.
Proof.
 intros State Closed Input Zero Run.
 exact(checker_level_imax_zero fuel names levels s budget input zero value returned final(checker_level_comparison_below fuel names levels)State Closed Input Zero Run).
Qed.
Print Assumptions checker_level_leq_zero.
Print Assumptions checker_level_leq_zero_accepted.
Print Assumptions checker_level_rest_zero_closed.
Print Assumptions checker_level_cases_zero_closed.
Print Assumptions checker_level_imax_zero_closed.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={name:next(i for i,f in enumerate(functions)if f[0]==name) for name in ['lv_rest','lv_leq']}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({v//32 for v in indices.values()}))).replace('@LOOKUPS@',LOOKUPS)
 for name,index in indices.items():text=text.replace('@'+name[3:].upper()+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerLevelLeqZero.v').write_text(text)
 print('Generated complete original comparison-to-zero endpoints with recursive premises discharged.')
if __name__=='__main__':main()
