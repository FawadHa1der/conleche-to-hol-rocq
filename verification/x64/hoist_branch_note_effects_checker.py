#!/usr/bin/env python3
"""Retain exact note/counter/memory effects in constant and projection branches."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode AguaLHoistNoteKeys
 AguaLHoistNotesFold AguaLHoistCountedCalls AguaCheckerHoistOtherChildren AguaCheckerHoistNoteFold AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode AguaLHoistNotesFold.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checkerNoteStart table s key:=notes table(locals s 1)(locals s 2)(locals s 3)(locals s 4)[key](locals s 5)(heap s).
Theorem checker_hoist_const_note_effect fuel s name levels signal final table:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->
 physicalExprView(heap s)(locals s 0)=Some(NodeConst name levels)->
 branchNote AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name s signal final->
 exists count,signal=Returned[count]/\
 AguaLHoistCountedCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(sub(locals s 6)(W 1))[]
 (fst(checkerNoteStart table s name))(snd(checkerNoteStart table s name))count(heap final).
Proof.
 intros Relation View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 destruct(checker_hoist_note_fold fuel start name(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)table returned last
 ltac:(rewrite Memory;exact Relation)(AguaLHoistNoteKeys.constant _ _ _ _ View)Call)
 as[Values[Last Locals]].
 rewrite Memory in Values,Last.
 exists(fst(checkerNoteStart table s name));split;[rewrite Values in Signal;exact Signal|].
 subst final;cbn[heap setLoc];rewrite Last;constructor.
Qed.
Theorem checker_hoist_proj_note_effect fuel s name field child signal final table:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->
 physicalExprView(heap s)(locals s 0)=Some(NodeProj name field child)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_proj" s signal final->
 exists count,signal=Returned[count]/\
 AguaLHoistCountedCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(sub(locals s 6)(W 1))[child]
 (fst(checkerNoteStart table s name))(snd(checkerNoteStart table s name))count(heap final).
Proof.
 intros Relation View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeProj name field child))by(rewrite Memory;exact View).
 destruct(checker_hoist_proj_children fuel start(locals s 0)name field child
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1))returned last StartView Call)
 as[v1[a1[v2[a2[Note[Child[Values[Last Frame]]]]]]]].
 pose(pairStart:=pairState false(State(heap start)(localsInit[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;sub(locals s 6)(W 1)]))).
 destruct(checker_hoist_note_fold(Nat.pred fuel)pairStart name(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)table v1 a1
 ltac:(change(HoistSparseRelation(MemoSchema 76(W 75))(heap start)table);rewrite Memory;exact Relation)
 (AguaLHoistNoteKeys.projection _ _ _ _ _ View)Note)
 as[NoteValues[NoteMemory NoteLocals]].
 change(v1=[fst(notes table(locals s 1)(locals s 2)(locals s 3)(locals s 4)[name](locals s 5)(heap start))])in NoteValues.
 change(heap a1=snd(notes table(locals s 1)(locals s 2)(locals s 3)(locals s 4)[name](locals s 5)(heap start)))in NoteMemory.
 rewrite Memory in NoteValues,NoteMemory.
 assert(NoteCount:walkCount v1=fst(checkerNoteStart table s name))by(rewrite NoteValues;reflexivity).
 exists(walkCount v2);split;[rewrite Values in Signal;exact Signal|].
 subst final last;cbn[heap setLoc];unfold checkerNoteStart;rewrite <-NoteMemory.
 change(AguaLHoistCountedCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(sub(locals s 6)(W 1))[child]
 (fst(checkerNoteStart table s name))(heap a1)(walkCount v2)(heap a2)).
 rewrite <-NoteCount;eapply AguaLHoistCountedCalls.single with(start:=setLoc a1 5(walkCount v1));exact Child.
Qed.
Print Assumptions checker_hoist_const_note_effect.
Print Assumptions checker_hoist_proj_note_effect.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBranchNoteEffects.v').write_text(TEXT)
 print('Generated exact direct-note effect and count threading for constant/projection branches.')
if __name__=='__main__':main()
