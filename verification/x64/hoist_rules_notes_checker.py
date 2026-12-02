#!/usr/bin/env python3
"""Connect actual rule traversal to ordered note/count/memory correspondence."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistRulesGo AguaLHoistRuleKeys AguaLHoistRulesNotes
 AguaLHoistNoteEffect AguaLHoistRulePartNotes AguaLHoistPairTrace
 AguaCheckerHoistRules AguaCheckerHoistWalkNotes AguaCheckerHoistEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistRulesGo AguaLHoistRuleKeys AguaLHoistNoteEffect AguaLHoistRulePartNotes AguaLHoistPairTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_rules_notes names levels lists graph nameTable:
 RulesNotesSound AguaCheckerSourceProgram "hoist_rules_go" names levels lists graph nameTable.
Proof.
 unfold RulesNotesSound;intros fuel current index target stack count base bound cursor s values final keys expressions table seen accumulated
 Bound Length Keys Meanings State Call.
 destruct(AguaLHoistRulesGo.execution AguaCheckerSourceProgram fuel "hoist_rules_go" "hoist_walk"
 current index target stack count base bound cursor s values final checker_hoist_rules_go_lookup Call)
 as[finalCount[Values[Locals Trace]]].
 destruct(AguaLHoistRulesNotes.trace AguaCheckerSourceProgram names levels lists graph nameTable
 current index target stack base bound cursor count(heap s)finalCount(heap final)Trace
 (checker_hoist_walk_notes names levels lists graph nameTable)
 (fun fuel args start returned last Run=>proj2(checker_hoist_source_frame "hoist_walk" fuel args start returned last checker_hoist_effects_hoist_walk_member Run))
 keys expressions table seen accumulated Bound Length Keys Meanings State)
 as[finalTable[finalSeen[words[added[Final[Runs[Decoded[Notes Frame]]]]]]]].
 exists finalTable,finalSeen,words,added;rewrite Values;cbn[walkCount hd];
 exact(conj Final(conj Runs(conj Decoded(conj Notes Frame)))).
Qed.
Print Assumptions checker_hoist_rules_notes.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistRulesNotes.v').write_text(TEXT)
 print('Generated actual stored-rule traversal with ordered note effects and exact returned count.')
if __name__=='__main__':main()
