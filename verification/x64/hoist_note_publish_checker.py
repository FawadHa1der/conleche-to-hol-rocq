#!/usr/bin/env python3
"""Prove original hoist_note publishes one exact source target mark and stack entry."""
import argparse
from pathlib import Path

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistWalk X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLFrontNameMeaning AguaLPrepFrontWriteMeaning AguaLHoistMemoRelation AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistFrame
 AguaLHoistIndexWords AguaLHoistNote AguaLHoistNoteDecision AguaLHoistNoteMemory AguaLHoistTargetArray AguaLHoistTargetMark AguaLHoistStackArray
 AguaCheckerHoistNote AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontNameMeaning AguaLPrepFrontWriteMeaning
 AguaLHoistMemoRelation AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistFrame AguaLHoistIndexWords AguaLHoistNote AguaLHoistNoteDecision AguaLHoistNoteMemory
 AguaLHoistTargetArray AguaLHoistTargetMark AguaLHoistStackArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub.
Theorem checker_hoist_note_skip fuel s key name index current target stack count sourcePosition sourceCurrent sourceIndex targets size table values final:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->FrontNameMeaning(heap s)key name->
 SourceHoistIndex.Bounded size sourceIndex->U index=Z.of_nat sourcePosition->U current=Z.of_nat sourceCurrent->
 (sourcePosition<size)%nat->(sourceCurrent<size)%nat->Z.of_nat size<wordModulus->List.length targets=size->TargetArray(heap s)target targets->
 eligible sourcePosition sourceCurrent targets(SourceHoistIndex.get sourceIndex name)=false->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_note"[key;index;current;target;stack;count]s=Ok(values,final)->
 values=[count]/\final=s.
Proof.
 intros Relation Meaning Name Bounded Position Current PositionInside CurrentInside Size Length Cells Skip Run.
 destruct(checker_hoist_note_decision fuel s key name index current target stack count sourcePosition sourceCurrent sourceIndex targets size table values final
 Relation Meaning Name Bounded Position Current PositionInside CurrentInside Size Length Cells Run)as[Values[Memory[Locals Rest]]].
 rewrite Skip in Values,Memory;split;[exact Values|destruct s,final;cbn[heap locals]in *;subst;reflexivity].
Qed.
Theorem checker_hoist_note_publish fuel s key name index current target stack count total sourcePosition sourceCurrent sourceIndex targets entries table values final:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->FrontNameMeaning(heap s)key name->
 SourceHoistIndex.Bounded(List.length targets)sourceIndex->U index=Z.of_nat sourcePosition->U current=Z.of_nat sourceCurrent->
 U index<U total->U current<U total->U total=Z.of_nat(List.length targets)->
 PreparationWorkspace(heap s)target stack total->U count=Z.of_nat(List.length entries)->U count<U total->
 TargetArray(heap s)target targets->StackArray(heap s)stack entries->
 eligible sourcePosition sourceCurrent targets(SourceHoistIndex.get sourceIndex name)=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_note"[key;index;current;target;stack;count]s=Ok(values,final)->
 exists chosen next,SourceHoistIndex.get sourceIndex name=Some chosen/\values=[next]/\U next=Z.of_nat(List.length(entries++[chosen]))/\
 TargetArray(heap final)target(SourceHoistWalk.mark chosen sourcePosition targets)/\StackArray(heap final)stack(entries++[chosen])/\
 PreparationWorkspace(heap final)target stack total/\locals final=locals s/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)table/\HoistFrame(heap s)(heap final).
Proof.
 intros Relation Meaning Name Bounded Position Current PositionInside CurrentInside Total Geometry Count CountInside Cells Stack Push Run.
 assert(SourcePosition:(sourcePosition<List.length targets)%nat)by lia.
 assert(SourceCurrent:(sourceCurrent<List.length targets)%nat)by lia.
 assert(Size:Z.of_nat(List.length targets)<wordModulus)by(rewrite <-Total;exact(proj2(U_range total))).
 destruct(checker_hoist_note_decision fuel s key name index current target stack count sourcePosition sourceCurrent sourceIndex targets(List.length targets)table values final
 Relation Meaning Name Bounded Position Current SourcePosition SourceCurrent Size eq_refl Cells Run)
 as[Values[Memory[Locals[Result[Frame Frontier]]]]].
 rewrite Push in Values,Memory.
 destruct(SourceHoistIndex.get sourceIndex name)as[chosen|]eqn:Found;[|discriminate].
 pose proof(Bounded name chosen Found)as Chosen.
 pose proof(lookup_meaning(heap s)table sourceIndex key name Meaning Name)as Lookup;rewrite Found in Lookup.
 rewrite Lookup,AguaLHoistIndexWords.encoded_address,AguaLHoistIndexWords.encoded_predecessor,(position_word index sourcePosition Position)in Memory.
 change(heap final=noteWrite(heap s)target stack count(W(Z.of_nat chosen))(indexWord sourcePosition))in Memory.
 exists chosen,(add count(W 1));split;[reflexivity|split;[exact Values|split]].
 - rewrite add_unsigned;change((U count+1)mod wordModulus=Z.of_nat(List.length(entries++[chosen]))).
   rewrite Z.mod_small by(pose proof(U_range count);pose proof(U_range total);lia).
   rewrite length_app,Nat2Z.inj_add;cbn[List.length];lia.
 - split.
   + rewrite Memory;exact(target_mark(heap s)target stack total count chosen sourcePosition targets Geometry Total CountInside Chosen SourcePosition Cells).
   + split.
     * rewrite Memory;apply(AguaLHoistStackArray.push(heap s)target stack total count chosen(indexWord sourcePosition)entries Geometry Count CountInside);[lia|exact Stack].
     * split;[rewrite Memory;apply note_write_geometry;exact Geometry|exact(conj Locals(conj Result Frame))].
Qed.
Print Assumptions checker_hoist_note_skip.
Print Assumptions checker_hoist_note_publish.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistNotePublish.v').write_text(text)
 print('Generated original dependency note source target-mark and stack-publication theorem.')
if __name__=='__main__':main()
