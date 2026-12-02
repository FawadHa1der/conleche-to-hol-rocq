#!/usr/bin/env python3
"""Project actual constant/projection notes and recursive children with preserved state."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode
 AguaLHoistHandleModel AguaLHoistChildrenCalls AguaLHoistNoteKeys
 AguaCheckerHoistOtherChildren AguaCheckerHoistNoteSeen AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_const_calls fuel s name levels signal final table nameTable:
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)nameTable->
 physicalExprView(heap s)(locals s 0)=Some(NodeConst name levels)->
 branchNote AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name s signal final->
 exists initial,HoistSparseRelation(MemoSchema 75(W 73))initial table/\
 HoistSparseRelation(MemoSchema 76(W 75))initial nameTable/\HoistFrame(heap s)initial/\
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)[]initial(heap final).
Proof.
 intros Seen Names View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 destruct(checker_hoist_note_seen fuel start name(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)
 table nameTable returned last ltac:(rewrite Memory;exact Seen)ltac:(rewrite Memory;exact Names)
 (AguaLHoistNoteKeys.constant _ _ _ _ View)Call)as[LastSeen[LastNames[Frame Values]]].
 exists(heap last);split;[exact LastSeen|split;[exact LastNames|split]].
 - rewrite <-Memory;exact Frame.
 - subst final;cbn[heap setLoc];constructor.
Qed.
Theorem checker_hoist_proj_calls fuel s name field child signal final table nameTable:
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)nameTable->
 physicalExprView(heap s)(locals s 0)=Some(NodeProj name field child)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_proj" s signal final->
 exists initial,HoistSparseRelation(MemoSchema 75(W 73))initial table/\
 HoistSparseRelation(MemoSchema 76(W 75))initial nameTable/\HoistFrame(heap s)initial/\
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)[child]initial(heap final).
Proof.
 intros Seen Names View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeProj name field child))by(rewrite Memory;exact View).
 destruct(checker_hoist_proj_children fuel start(locals s 0)name field child
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1))returned last StartView Call)
 as[v1[a1[v2[a2[Note[Child[Values[Last Frame]]]]]]]].
 pose(pairStart:=pairState false(State(heap start)(localsInit[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;sub(locals s 6)(W 1)]))).
 destruct(checker_hoist_note_seen(Nat.pred fuel)pairStart name(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)
 table nameTable v1 a1 ltac:(change(HoistSparseRelation(MemoSchema 75(W 73))(heap start)table);rewrite Memory;exact Seen)
 ltac:(change(HoistSparseRelation(MemoSchema 76(W 75))(heap start)nameTable);rewrite Memory;exact Names)
 (AguaLHoistNoteKeys.projection _ _ _ _ _ View)Note)as[LastSeen[LastNames[NoteFrame NoteValues]]].
 exists(heap a1);split;[exact LastSeen|split;[exact LastNames|split]].
 - change(HoistFrame(heap start)(heap a1))in NoteFrame;rewrite <-Memory;exact NoteFrame.
 - subst final last;cbn[heap setLoc].
   eapply AguaLHoistChildrenCalls.single with(start:=setLoc a1 5(walkCount v1));exact Child.
Qed.
Print Assumptions checker_hoist_const_calls.
Print Assumptions checker_hoist_proj_calls.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBranchNoteCalls.v').write_text(TEXT)
 print('Generated actual note/child call sequencing with preserved memos.')
if __name__=='__main__':main()
