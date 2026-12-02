#!/usr/bin/env python3
"""Connect successful actual recursive hoist execution to exact source dependency membership."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax SourceUsedConstants X64Words AguaL AguaLArenaExprMeaningExtension
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistHandleSoundness AguaLHoistHandleDeclarations
 AguaLHoistChildrenCalls SourceUsedConstantsDeclarations AguaCheckerHoistWalkModel AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistExecutionState.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_hoist_walk_references names levels lists graph nameTable fuel key expression s index current target stack count limit values final table:
 FrontExprMeaning names levels lists graph key expression->Ready graph nameTable table[](heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_walk"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists finalTable finalSeen references,Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Run names graph[][]key finalSeen references/\
 (forall name,In name references<->In name(snd(SourceUsedConstants.go[][]expression))).
Proof.
 intros Expression State Call.
 destruct(checker_hoist_walk_model names levels lists graph nameTable fuel key expression s index current target stack count limit values final table[][]Expression State Call)
 as[finalTable[finalSeen[references[Final Run]]]].
 exists finalTable,finalSeen,references;split;[exact Final|split;[exact Run|]].
 exact(AguaLHoistHandleSoundness.source_membership names levels lists graph key expression finalSeen references Expression Run).
Qed.
Theorem checker_hoist_declaration_calls_references names levels lists graph nameTable fuel keys declaration first last table:
 Forall2(FrontExprMeaning names levels lists graph)keys(SourceUsedConstantsDeclarations.declarationExpressions declaration)->
 Ready graph nameTable table[]first->AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram fuel keys first last->
 exists finalTable finalSeen references,Ready graph nameTable finalTable finalSeen last/\
 AguaLHoistHandleModel.Runs names graph[][]keys finalSeen references/\
 (forall name,In name references<->In name(SourceUsedConstants.used declaration)).
Proof.
 intros Expressions State Calls.
 destruct(AguaLHoistExecutionState.sequence AguaCheckerSourceProgram fuel names levels lists graph nameTable
 (checker_hoist_walk_model names levels lists graph nameTable fuel)keys first last Calls
 (SourceUsedConstantsDeclarations.declarationExpressions declaration)table[][]Expressions State)
 as[finalTable[finalSeen[references[Final Runs]]]].
 exists finalTable,finalSeen,references;split;[exact Final|split;[exact Runs|]].
 exact(AguaLHoistHandleDeclarations.declaration_membership names levels lists graph keys declaration finalSeen references Expressions Runs).
Qed.
Print Assumptions checker_hoist_walk_references.
Print Assumptions checker_hoist_declaration_calls_references.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistWalkReferences.v').write_text(TEXT)
 print('Generated actual recursive expression source-reference membership and declaration-call composition.')
if __name__=='__main__':main()
