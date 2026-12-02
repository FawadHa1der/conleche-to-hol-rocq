#!/usr/bin/env python3
"""Derive original rule-loop dependencies from full physical rule records."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLFrontFullMemoryExprTable AguaLFrontInductivePermanentRuleVector
 SourceUsedConstantsSequence AguaLHoistExecutionState AguaLHoistFrame AguaLHoistHandleDeclarations
 AguaLHoistReadbackFuel AguaLHoistRuleVectorReadback AguaLHoistRuleReferences AguaCheckerHoistRules AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLFrontFullMemoryExprTable AguaLFrontInductivePermanentRuleVector SourceUsedConstantsSequence
 AguaLHoistExecutionState AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_rules_source names levels lists graph nameTable fuel current index target stack count base bound s values final table rules:
 NameStores names(heap s)->UniverseListsObserved lists(heap s)->Ready graph nameTable table[](heap s)->
 PermanentRuleVector levels(heap s)base rules->U bound=Z.of_nat(List.length rules)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_rules_go"
 [current;index;target;stack;count;base;bound;W 0]s=Ok(values,final)->
 exists finalCount finalTable finalSeen references,values=[finalCount]/\locals final=locals s/\
 Ready graph nameTable finalTable finalSeen(heap final)/\HoistFrame(heap s)(heap final)/\
 (forall name,In name references<->In name(referencesMany(map rr_rhs rules))).
Proof.
 intros Names Lists State Vector Bound Call.
 assert(Fits:Z.of_nat(List.length rules)<wordModulus)by(rewrite <-Bound;exact(proj2(U_range bound))).
 destruct(AguaLHoistRuleVectorReadback.vector levels(heap s)base rules Vector Fits)
 as[keys[expressions[Keys[Length[Readbacks References]]]]].
 destruct(AguaLHoistReadbackFuel.common names levels lists graph(heap s)keys expressions Names Lists(proj2(proj2(proj2 State)))Readbacks)
 as[nf[lf Meanings]].
 assert(LengthWord:Z.of_nat(List.length keys)=U bound-U(W 0))by(rewrite Length,Bound;change(U(W 0))with 0;lia).
 destruct(checker_hoist_rules_go_model _ _ _ graph nameTable fuel current index target stack count base bound(W 0)s values final
 keys expressions table[][]ltac:(change(U(W 0))with 0;exact(proj1(U_range bound)))LengthWord Keys Meanings State Call)
 as[finalCount[finalTable[finalSeen[references[Values[Locals[Final[Runs Frame]]]]]]]].
 exists finalCount,finalTable,finalSeen,references;split;[exact Values|split;[exact Locals|split;[exact Final|split;[exact Frame|]]]].
 intro name;rewrite <-(AguaLHoistRuleReferences.sequence expressions rules References).
 exact(AguaLHoistHandleDeclarations.sequence_membership _ _ _ graph keys expressions finalSeen references Meanings Runs name).
Qed.
Print Assumptions checker_hoist_rules_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistRuleSource.v').write_text(TEXT)
 print('Generated actual rule-loop reference membership from complete physical records.')
if __name__=='__main__':main()
