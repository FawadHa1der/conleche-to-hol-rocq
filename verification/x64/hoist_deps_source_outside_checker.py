#!/usr/bin/env python3
"""Retain the order vector and control frontier through actual declaration dependencies."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistNoteFold X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLFrontNameMeaning AguaLFrontDeclPushCode AguaLFrontFullDeclarationRow
 AguaLHoistSourceIndex AguaLHoistFrame AguaLHoistExecutionState AguaLHoistKeyGroups AguaLHoistNoteEffect
 AguaLHoistNoteState AguaLHoistNotesSource AguaLArenaMemory AguaLHoistSeenOnly AguaLHoistNoteOutside AguaLHoistNotesOutside SourceUsedConstants AguaCheckerHoistDepsNotesSource AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLFrontNameMeaning AguaLFrontDeclPushCode
 AguaLFrontFullDeclarationRow AguaLHoistSourceIndex AguaLHoistFrame AguaLHoistExecutionState AguaLHoistNoteEffect AguaLHoistNoteState AguaLArenaMemory AguaLHoistSeenOnly AguaLHoistNoteOutside.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_deps_source_outside names levels lists graph nameTable lookup fuel current index row target stack count total
 sourceIndex sourceCurrent targets entries s values final table seen declaration:
 NameStores names(heap s)->UniverseListsObserved lists(heap s)->Ready graph nameTable table seen(heap s)->
 FullDeclarationRow levels(heap s)row declaration->IndexMeaning(heap s)nameTable lookup->
 SourceHoistIndex.Bounded(List.length targets)lookup->
 U index=Z.of_nat sourceIndex->U current=Z.of_nat sourceCurrent->
 (sourceIndex<List.length targets)%nat->(sourceCurrent<List.length targets)%nat->
 NoteState(heap s)target stack total count targets entries->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps_of"
 [current;index;declRowBase row;target;stack;count]s=Ok(values,final)->
 exists finalCount finalTable finalSeen references,values=[finalCount]/\locals final=locals s/\
 Ready graph nameTable finalTable finalSeen(heap final)/\HoistFrame(heap s)(heap final)/\
 (forall name,In name references<->In name(SourceUsedConstants.used declaration))/\
 let source:=SourceHoistNoteFold.notes lookup sourceIndex sourceCurrent references targets entries in
 NoteState(heap final)target stack total finalCount(fst source)(snd source)/\
 Outside target stack total(heap s)(heap final)/\
 (forall address,address<>W 73->address<>W 74->
 readWord(heap final)(tier0 1)address=readWord(heap s)(tier0 1)address).
Proof.
 intros Names Lists Ready Row IndexMeaning Bounded Index Current IndexBound CurrentBound State Call.
 destruct(checker_hoist_deps_source_notes names levels lists graph nameTable fuel current index row target stack count s values final table seen declaration
 Names Lists Ready Row Call)
 as[finalCount[finalTable[finalSeen[words[references[nf[Values[Locals[Final[Frame[Decoded[Effect Membership]]]]]]]]]]]].
 assert(Readbacks:Forall2(FrontNameMeaning(heap s))words references).
 { eapply AguaLHoistKeyGroups.relation_mono;[|exact Decoded].
   intros key name Read;exists nf;exact Read. }
 pose proof(AguaLHoistNotesSource.fold names nameTable lookup index current target stack total sourceIndex sourceCurrent words
 (heap s)count targets entries references Names IndexMeaning Readbacks Bounded Index Current IndexBound CurrentBound State)as Fold.
 pose proof(AguaLHoistNotesOutside.fold names nameTable lookup index current target stack total sourceIndex sourceCurrent words
 (heap s)count targets entries references Names IndexMeaning Readbacks Bounded Index Current IndexBound CurrentBound State)as OutsideFold.
 destruct Effect as[Count Only];cbv zeta in Fold;rewrite <-Count in Fold.
 exists finalCount,finalTable,finalSeen,references;split;[exact Values|split;[exact Locals|split;[exact Final|split;[exact Frame|split;[exact Membership|]]]]].
 split;[eapply AguaLHoistNoteState.seen_frame;[exact Only|exact Fold]|split].
 - eapply AguaLHoistNoteOutside.trans;[exact OutsideFold|apply AguaLHoistNoteOutside.seen;exact Only].
 - intros address First Second;rewrite(seen_control _ _ Only address First Second).
   apply AguaLHoistNotesOutside.control.
Qed.
Print Assumptions checker_hoist_deps_source_outside.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistDepsSourceOutside.v').write_text(TEXT)
 print('Generated actual declaration order-vector and control-frontier preservation.')
if __name__=='__main__':main()
