#!/usr/bin/env python3
"""Connect original hoist_names to every complete source declaration row."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_names')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning AguaLDeclNameSequence AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontFullDeclarationRow
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistIndexInsert AguaLHoistSourceIndex AguaLHoistRowNames AguaLHoistNames
 AguaCheckerHoistSourceIndex AguaCheckerHoistNamesGo AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontNameMeaning AguaLDeclNameSequence AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontFullDeclarationRow AguaLHoistMemoRelation AguaLHoistFrame
 AguaLHoistIndexInsert AguaLHoistSourceIndex AguaLHoistRowNames AguaLHoistNames.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_names_definition:AguaCheckerSourceFn{index:04d}=exactHoistNames "hoist_ins" "hoist_names_go".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_names_lookup:lookup AguaCheckerSourceProgram "hoist_names"=Some(exactHoistNames "hoist_ins" "hoist_names_go").
Proof. rewrite <-checker_hoist_names_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add X64Words.eqb.
'''
 text+=r'''Theorem checker_hoist_names_call_source names levels position base m final
 (Call:NamesCall AguaCheckerSourceProgram "hoist_ins" "hoist_names_go" position base m final)
 sourcePosition sourceIndex table sourceNames:
 U position=Z.of_nat sourcePosition->NameLevelState names levels m->nameScratchOpen names=false->
 HoistSparseRelation(MemoSchema 76(W 75))m table->IndexMeaning m table sourceIndex->RowNames m base sourceNames->
 exists table',NameLevelState names levels final/\HoistSparseRelation(MemoSchema 76(W 75))final table'/\
 IndexMeaning final table'(SourceHoistIndex.names sourcePosition sourceNames sourceIndex)/\HoistFrame m final.
Proof.
 intros Position State Closed Relation Meaning Row.
 destruct Call as[fuel start returned after Kind Heap Run|fuel start returned after Kind Heap Run].
 - destruct Row as[[_ [name[Names Name]]]|[Tag _]];[subst sourceNames|rewrite Tag,X64Words.eqb_refl in Kind;discriminate].
   assert(StateStart:NameLevelState names levels(heap start))by(rewrite Heap;exact State).
   assert(RelationStart:HoistSparseRelation(MemoSchema 76(W 75))(heap start)table)by(rewrite Heap;exact Relation).
   assert(MeaningStart:IndexMeaning(heap start)table sourceIndex)by(rewrite Heap;exact Meaning).
   assert(NameStart:FrontNameMeaning(heap start)(readWord m(tier0 67)(add base(W 1)))name)by(rewrite Heap;exact Name).
   destruct(checker_hoist_ins_source_name names levels fuel start(readWord m(tier0 67)(add base(W 1)))name position sourcePosition sourceIndex table returned after
     StateStart Closed RelationStart MeaningStart NameStart Position Run)
     as[Values[Locals[After[Result[Added[Frame Rest]]]]]].
   rewrite Heap in Frame;exists(insertFirst table(readWord m(tier0 67)(add base(W 1)))(add position(W 1))).
   exact(conj After(conj Result(conj Added Frame))).
 - destruct Row as[[Tag _]|[Tag[Count Sequence]]];[rewrite Tag in Kind;discriminate|].
   assert(StateStart:NameLevelState names levels(heap start))by(rewrite Heap;exact State).
   assert(RelationStart:HoistSparseRelation(MemoSchema 76(W 75))(heap start)table)by(rewrite Heap;exact Relation).
   assert(MeaningStart:IndexMeaning(heap start)table sourceIndex)by(rewrite Heap;exact Meaning).
   assert(SequenceStart:AguaLDeclNameSequence.DeclNameSequence(heap start)(readWord m(tier0 67)(add base(W 2)))(W 0)sourceNames)by(rewrite Heap;exact Sequence).
   assert(Bound:U(W 0)<=U(readWord m(tier0 67)(add base(W 3)))).
   { change(0<=U(readWord m(tier0 67)(add base(W 3))));exact(proj1(U_range _)). }
   assert(Length:Z.of_nat(List.length sourceNames)=U(readWord m(tier0 67)(add base(W 3)))-U(W 0)).
   { change(Z.of_nat(List.length sourceNames)=U(readWord m(tier0 67)(add base(W 3)))-0);lia. }
   destruct(checker_hoist_names_go_source names levels fuel start position(readWord m(tier0 67)(add base(W 2)))
     (readWord m(tier0 67)(add base(W 3)))(W 0)sourcePosition sourceIndex table sourceNames returned after
     Position Bound Length StateStart Closed RelationStart MeaningStart SequenceStart Run)as[Values[Locals Result]].
   rewrite Heap in Result;exact Result.
Qed.
Theorem checker_hoist_names_source names levels fuel s position row declaration sourcePosition sourceIndex table values final:
 U position=Z.of_nat sourcePosition->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->FullDeclarationRow levels(heap s)row declaration->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_names"[position;declRowBase row]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\exists table',NameLevelState names levels(heap final)/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)table'/\
 IndexMeaning(heap final)table'(SourceHoistIndex.names sourcePosition(decl_names declaration)sourceIndex)/\HoistFrame(heap s)(heap final).
Proof.
 intros Position State Closed Relation Meaning Row Run.
 destruct(AguaLHoistNames.execution AguaCheckerSourceProgram fuel "hoist_names" "hoist_ins" "hoist_names_go" position(declRowBase row)s values final
   checker_hoist_names_lookup Run)as[Values[Locals Call]].
 split;[exact Values|split;[exact Locals|]].
 exact(checker_hoist_names_call_source names levels position(declRowBase row)(heap s)(heap final)Call sourcePosition sourceIndex table(decl_names declaration)
   Position State Closed Relation Meaning(source_row levels(heap s)row declaration Row)).
Qed.
Print Assumptions checker_hoist_names_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistNames.v').write_text(text)
 print('Generated source index correspondence for every complete ordinary and inductive row.')
if __name__=='__main__':main()
