#!/usr/bin/env python3
"""Bind exact stored-rule iteration to actual expression-run semantics."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_rules_go')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistRulesGo AguaLHoistRuleKeys AguaLHoistRulesSemantics
 AguaCheckerHoistWalkModel AguaCheckerHoistEffects AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistRulesGo AguaLHoistRuleKeys.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_rules_go_definition:AguaCheckerSourceFn{index:04d}=exactRulesGo "hoist_rules_go" "hoist_walk".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_rules_go_lookup:lookup AguaCheckerSourceProgram "hoist_rules_go"=Some(exactRulesGo "hoist_rules_go" "hoist_walk").
Proof. rewrite <-checker_hoist_rules_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
 text+=r'''Theorem checker_hoist_rules_go_model names levels lists graph nameTable fuel current index target stack count base bound cursor s values final
 keys expressions table seen accumulated:
 U cursor<=U bound->Z.of_nat(List.length keys)=U bound-U cursor->
 RuleKeys(heap s)base cursor keys->Forall2(FrontExprMeaning names levels lists graph)keys expressions->
 Ready graph nameTable table seen(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_rules_go"
 [current;index;target;stack;count;base;bound;cursor]s=Ok(values,final)->
 exists finalCount finalTable finalSeen finalNames,values=[finalCount]/\locals final=locals s/\
 Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen finalNames/\HoistFrame(heap s)(heap final).
Proof.
 intros Bound Length Keys Meanings State Call.
 destruct(AguaLHoistRulesGo.execution AguaCheckerSourceProgram fuel "hoist_rules_go" "hoist_walk"
 current index target stack count base bound cursor s values final checker_hoist_rules_go_lookup Call)
 as[finalCount[Values[Locals Trace]]].
 destruct(AguaLHoistRulesSemantics.trace AguaCheckerSourceProgram names levels lists graph nameTable
 current index target stack base bound cursor count(heap s)finalCount(heap final)Trace
 (checker_hoist_walk_model names levels lists graph nameTable)
 (fun fuel args start returned last Run=>proj2(checker_hoist_source_frame "hoist_walk" fuel args start returned last checker_hoist_effects_hoist_walk_member Run))
 keys expressions table seen accumulated Bound Length Keys Meanings State)
 as[finalTable[finalSeen[finalNames[Final[Runs Frame]]]]].
 exists finalCount,finalTable,finalSeen,finalNames;exact(conj Values(conj Locals(conj Final(conj Runs Frame)))).
Qed.
Print Assumptions checker_hoist_rules_go_model.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistRules.v').write_text(text)
 print('Generated exact rule loop and successful-expression model composition.')
if __name__=='__main__':main()
