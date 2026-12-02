#!/usr/bin/env python3
"""Connect actual block traversal to ordered note/count/memory correspondence."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistBlockCode AguaLHoistBlockGo AguaLHoistBlockKeys
 AguaLHoistDirectWords AguaLHoistNoteEffect AguaLHoistBlockNotes
 AguaCheckerHoistBlock AguaCheckerHoistRulesNotes AguaCheckerHoistWalkNotes AguaCheckerHoistEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistBlockCode AguaLHoistBlockKeys AguaLHoistDirectWords AguaLHoistNoteEffect.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_block_notes names levels lists graph nameTable fuel current index target stack count base bound cursor s values final
 groups expressions table seen accumulated:
 U cursor<=U bound->Z.of_nat(List.length groups)=U bound-U cursor->BlockKeys(heap s)base cursor groups->
 Forall2(Forall2(FrontExprMeaning names levels lists graph))groups expressions->Ready graph nameTable table seen(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_block_go"
 [current;index;target;stack;count;base;bound;cursor]s=Ok(values,final)->
 exists finalCount finalTable finalSeen words added,values=[finalCount]/\locals final=locals s/\
 Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Runs names graph seen accumulated(List.concat groups)finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 Effect nameTable index current target stack words count(heap s)finalCount(heap final)/\HoistFrame(heap s)(heap final).
Proof.
 intros Bound Length Keys Meanings State Call.
 destruct(AguaLHoistBlockGo.execution AguaCheckerSourceProgram fuel "hoist_block_go" "hoist_walk" "hoist_rules_go"
 current index target stack count base bound cursor s values final checker_hoist_block_go_lookup Call)
 as[finalCount[Values[Locals Trace]]].
 destruct(AguaLHoistBlockNotes.trace AguaCheckerSourceProgram "hoist_rules_go" names levels lists graph nameTable
 current index target stack base bound cursor count(heap s)finalCount(heap final)Trace
 (checker_hoist_walk_notes names levels lists graph nameTable)
 (fun fuel args start returned last Run=>proj2(checker_hoist_source_frame "hoist_walk" fuel args start returned last checker_hoist_effects_hoist_walk_member Run))
 (checker_hoist_rules_notes names levels lists graph nameTable)
 groups expressions table seen accumulated Bound Length Keys Meanings State)
 as[finalTable[finalSeen[words[added[Final[Runs[Decoded[Notes Frame]]]]]]]].
 exists finalCount,finalTable,finalSeen,words,added;exact(conj Values(conj Locals(conj Final(conj Runs(conj Decoded(conj Notes Frame)))))).
Qed.
Print Assumptions checker_hoist_block_notes.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBlockNotes.v').write_text(TEXT)
 print('Generated actual inductive-block traversal with ordered note effects and exact returned count.')
if __name__=='__main__':main()
