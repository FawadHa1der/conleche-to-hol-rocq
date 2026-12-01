#!/usr/bin/env python3
"""Bind the original dependency note to its source-index decision and actual writes."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_note')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontNameMeaning AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistTargetArray AguaLHoistIndexGet AguaLHoistSourceIndex
 AguaLHoistNote AguaLHoistNoteFrame AguaLHoistNoteDecision AguaCheckerHoistIndexGet AguaCheckerHoistMemoFind
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontNameMeaning AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistTargetArray AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistNote AguaLHoistNoteDecision.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_note_definition:AguaCheckerSourceFn{index:04d}=exactHoistNote "hoist_ix".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_note_lookup:lookup AguaCheckerSourceProgram "hoist_note"=Some(exactHoistNote "hoist_ix").
Proof. rewrite <-checker_hoist_note_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
 text+=r'''Theorem checker_hoist_note_source fuel s key name index current target stack count sourceIndex table values final:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->FrontNameMeaning(heap s)key name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_note"[key;index;current;target;stack;count]s=Ok(values,final)->
 let found:=match SourceHoistIndex.get sourceIndex name with None=>W 0|Some position=>indexWord position end in
 values=[noteCount(heap s)index current target count found]/\
 final=State(noteMemory(heap s)index current target stack count found)(locals s).
Proof.
 intros Relation Meaning Name Run;cbn zeta.
 destruct(AguaLHoistNote.execution AguaCheckerSourceProgram fuel "hoist_note"(MemoSchema 76(W 75))"hoist_ix" "hn_find"
 s key index current target stack count values final table checker_hoist_note_lookup checker_hoist_ix_lookup checker_hn_find_lookup
 Relation(name_allowed(heap s)key name Name)Run)as[Values Final].
 rewrite(lookup_meaning(heap s)table sourceIndex key name Meaning Name)in Values,Final;exact(conj Values Final).
Qed.
Theorem checker_hoist_note_decision fuel s key name index current target stack count sourcePosition sourceCurrent sourceIndex targets size table values final:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->FrontNameMeaning(heap s)key name->
 SourceHoistIndex.Bounded size sourceIndex->U index=Z.of_nat sourcePosition->U current=Z.of_nat sourceCurrent->
 (sourcePosition<size)%nat->(sourceCurrent<size)%nat->Z.of_nat size<wordModulus->List.length targets=size->TargetArray(heap s)target targets->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_note"[key;index;current;target;stack;count]s=Ok(values,final)->
 values=[if eligible sourcePosition sourceCurrent targets(SourceHoistIndex.get sourceIndex name)then add count(W 1)else count]/\
 heap final=(if eligible sourcePosition sourceCurrent targets(SourceHoistIndex.get sourceIndex name)then
   set64(set64(heap s)(tier0 200)(targetAddress target(indexResult table key))(add index(W 1)))(tier0 200)(add stack count)(sub(indexResult table key)(W 1))else heap s)/\
 locals final=locals s/\HoistSparseRelation(MemoSchema 76(W 75))(heap final)table/\HoistFrame(heap s)(heap final)/\
 readWord(heap final)(tier0 1)(W 200)=readWord(heap s)(tier0 1)(W 200).
Proof.
 intros Relation Meaning Name Bounded Position Current PositionInside CurrentInside Size Length Cells Run.
 destruct(AguaLHoistNote.execution AguaCheckerSourceProgram fuel "hoist_note"(MemoSchema 76(W 75))"hoist_ix" "hn_find"
 s key index current target stack count values final table checker_hoist_note_lookup checker_hoist_ix_lookup checker_hn_find_lookup
 Relation(name_allowed(heap s)key name Name)Run)as[Values Final].
 pose proof(source_guard(heap s)table sourceIndex key name index current target sourcePosition sourceCurrent targets size
 Meaning Name Bounded Position Current PositionInside CurrentInside Size Length Cells)as Guard.
 subst final;cbn[heap locals].
 split;[unfold noteCount in Values;rewrite Guard in Values;exact Values|split].
 - unfold noteMemory;rewrite Guard;reflexivity.
 - split;[reflexivity|split].
   + apply AguaLHoistNoteFrame.sparse;[discriminate|exact Relation].
   + split;[apply AguaLHoistNoteFrame.frame|apply AguaLHoistNoteFrame.frontier].
Qed.
Print Assumptions checker_hoist_note_source.
Print Assumptions checker_hoist_note_decision.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistNote.v').write_text(text)
 print('Generated original dependency note with source guard, exact writes and retained source/memo state.')
if __name__=='__main__':main()
