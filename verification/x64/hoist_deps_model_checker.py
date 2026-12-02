#!/usr/bin/env python3
"""Compose actual declaration dispatch with checked expression and block walks."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaExprMeaningExtension
 AguaLHoistFrame AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistKeyGroups AguaLHoistOrdinaryKeys
 AguaLHoistDepsCode AguaLHoistDepsChoice AguaLHoistDepsKeys
 AguaCheckerHoistWalkModel AguaCheckerHoistEffects AguaCheckerHoistBlock AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaExprMeaningExtension
 AguaLHoistFrame AguaLHoistExecutionState AguaLHoistDepsCode AguaLHoistDepsKeys.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W readWord X64Words.eqb.
Theorem checker_hoist_deps_dispatch_model names levels lists graph nameTable fuel s signal final groups expressions table seen accumulated:
 Selected(heap s)(locals s 2)groups->
 Forall2(Forall2(FrontExprMeaning names levels lists graph))groups expressions->
 Ready graph nameTable table seen(heap s)->locals s 7=readWord(heap s)(tier0 67)(locals s 2)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(dispatchBody "hoist_walk" "hoist_block_go")s=Ok(signal,final)->
 exists count finalTable finalSeen finalNames,signal=Returned[count]/\Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Runs names graph seen accumulated(List.concat groups)finalSeen finalNames/\HoistFrame(heap s)(heap final).
Proof.
 intros Selection Meanings State Tag Call.
 destruct(AguaLHoistDepsChoice.execution AguaCheckerSourceProgram fuel s signal final
  (fun args start values last Run=>proj2(checker_hoist_source_frame "hoist_walk" fuel args start values last checker_hoist_effects_hoist_walk_member Run))
  Tag Call)as[count[Signal[Ordinary|Block]]].
 - destruct Ordinary as[NotBlock[Calls Frame]].
   destruct Selection as[[Ordinary Groups]|[IsBlock Rest]].
   + subst groups;inversion_clear Meanings as[|head values tail rest Head Tail].
     destruct(AguaLHoistExecutionState.sequence AguaCheckerSourceProgram fuel names levels lists graph nameTable
      (checker_hoist_walk_model names levels lists graph nameTable fuel)
      _ _ _ Calls values table seen accumulated Head State)
      as[finalTable[finalSeen[finalNames[Final Runs]]]].
     exists count,finalTable,finalSeen,finalNames;split;[exact Signal|split;[exact Final|split;[|exact Frame]]].
     cbn[List.concat];rewrite app_nil_r;exact Runs.
   + rewrite Tag,IsBlock,eqb_refl in NotBlock;discriminate.
 - destruct Block as[IsBlock[returned[after[Run[Count Final]]]]].
   destruct Selection as[[NotBlock Groups]|[Block[Length Keys]]].
   + rewrite <-Tag,IsBlock,eqb_refl in NotBlock;discriminate.
   + assert(LengthWord:Z.of_nat(List.length groups)=U(readWord(heap s)(tier0 67)(add(locals s 2)(W 3)))-U(W 0)).
     { rewrite Length;change(U(W 0))with 0;lia. }
     destruct(checker_hoist_block_go_model names levels lists graph nameTable fuel
      (locals s 0)(locals s 1)(locals s 3)(locals s 4)(locals s 5)
      (readWord(heap s)(tier0 67)(add(locals s 2)(W 2)))(readWord(heap s)(tier0 67)(add(locals s 2)(W 3)))(W 0)
      s returned after groups expressions table seen accumulated
      ltac:(change(U(W 0))with 0;exact(proj1(U_range _)))LengthWord Keys Meanings State Run)
      as[finalCount[finalTable[finalSeen[finalNames[Values[Locals[Last[Runs Frame]]]]]]]].
     exists count,finalTable,finalSeen,finalNames;split;[exact Signal|rewrite Final;exact(conj Last(conj Runs Frame))].
Qed.
Print Assumptions checker_hoist_deps_dispatch_model.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistDepsModel.v').write_text(TEXT)
 print('Generated actual declaration dispatch with physical selection and shared visited-state semantics.')
if __name__=='__main__':main()
