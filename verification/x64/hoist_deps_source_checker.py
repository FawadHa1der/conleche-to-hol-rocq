#!/usr/bin/env python3
"""Derive complete source declaration reference coverage from actual dependency dispatch."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontFullDeclarationRow AguaLFrontFullMemoryExprTable
 SourceUsedConstants SourceUsedConstantsSequence SourceUsedConstantsDeclarations AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistHandleDeclarations AguaLHoistKeyGroups AguaLHoistGroupReadbackFuel
 AguaLHoistDepsStart AguaLHoistDepsKeys AguaLHoistDepsReadback
 AguaCheckerHoistDeps AguaCheckerHoistDepsModel AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontFullDeclarationRow AguaLFrontFullMemoryExprTable
 SourceUsedConstantsSequence SourceUsedConstantsDeclarations AguaLHoistFrame AguaLHoistExecutionState AguaLHoistDepsStart.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_deps_source names levels lists graph nameTable fuel current index row target stack count s values final table seen declaration:
 NameStores names(heap s)->UniverseListsObserved lists(heap s)->Ready graph nameTable table seen(heap s)->
 FullDeclarationRow levels(heap s)row declaration->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps_of"
 [current;index;declRowBase row;target;stack;count]s=Ok(values,final)->
 exists finalCount finalTable finalSeen references,values=[finalCount]/\locals final=locals s/\
 Ready graph nameTable finalTable finalSeen(heap final)/\HoistFrame(heap s)(heap final)/\
 (forall name,In name references<->In name(SourceUsedConstants.used declaration)).
Proof.
 intros Names Lists State Row Call.
 destruct(AguaLHoistDepsReadback.source levels(heap s)row declaration Row)
 as[groups[expressions[Selection[Readbacks References]]]].
 destruct(AguaLHoistGroupReadbackFuel.common names levels lists graph(heap s)groups expressions
 Names Lists(proj2(proj2(proj2 State)))Readbacks)as[nf[lf Meanings]].
 destruct(checker_hoist_deps_ready graph nameTable fuel current index(declRowBase row)target stack count s values final table seen State Call)
 as[remaining[returned[after[signal[last[Branch[Values[Memory[Locals[After[Frame[RowSlot Tag]]]]]]]]]]]].
 assert(Selected:AguaLHoistDepsKeys.Selected(heap(taggedState returned after))(locals(taggedState returned after)2)groups).
 { rewrite RowSlot;exact(AguaLHoistDepsKeys.frame _ _ _ _ Frame Selection). }
 destruct(checker_hoist_deps_dispatch_model _ _ _ graph nameTable remaining(taggedState returned after)signal last
 groups expressions(fun _=>None)[][]Selected Meanings After Tag Branch)
 as[finalCount[finalTable[finalSeen[references[Signal[Final[Runs LastFrame]]]]]]].
 rewrite Signal in Values;cbn[retVal]in Values.
 exists finalCount,finalTable,finalSeen,references;split;[exact Values|split;[exact Locals|split;[rewrite Memory;exact Final|split]]].
 - rewrite Memory;exact(AguaLHoistFrame.trans _ _ _ Frame LastFrame).
 - intro name;rewrite SourceUsedConstantsDeclarations.exact_membership,<-References.
   exact(AguaLHoistHandleDeclarations.sequence_membership _ _ _ graph(List.concat groups)(List.concat expressions)finalSeen references
    (AguaLHoistKeyGroups.flatten _ _ _ groups expressions Meanings)Runs name).
Qed.
Print Assumptions checker_hoist_deps_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistDepsSource.v').write_text(TEXT)
 print('Generated full-row source dependency membership for actual hoist_deps_of execution.')
if __name__=='__main__':main()
