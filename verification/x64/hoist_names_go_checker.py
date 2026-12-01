#!/usr/bin/env python3
"""Prove the complete original block-name traversal builds the source index."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_names_go')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning AguaLDeclNameSequence
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistIndexInsert AguaLHoistSourceIndex AguaLHoistNameSequenceFrame AguaLHoistNamesGo
 AguaCheckerHoistSourceIndex AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontNameMeaning AguaLDeclNameSequence AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistIndexInsert AguaLHoistSourceIndex AguaLHoistNamesGo.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_names_go_definition:AguaCheckerSourceFn{index:04d}=exactHoistNamesGo "hoist_names_go" "hoist_ins".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_names_go_lookup:lookup AguaCheckerSourceProgram "hoist_names_go"=Some(exactHoistNamesGo "hoist_names_go" "hoist_ins").
Proof. rewrite <-checker_hoist_names_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
'''
 text+=r'''Theorem checker_hoist_names_trace names levels position base count index m final
 (Trace:NamesRun AguaCheckerSourceProgram "hoist_ins" position base count index m final):
 forall sourcePosition sourceIndex table sourceNames,
 U position=Z.of_nat sourcePosition->U index<=U count->Z.of_nat(List.length sourceNames)=U count-U index->
 NameLevelState names levels m->nameScratchOpen names=false->
 HoistSparseRelation(MemoSchema 76(W 75))m table->IndexMeaning m table sourceIndex->DeclNameSequence m base index sourceNames->
 exists table',NameLevelState names levels final/\HoistSparseRelation(MemoSchema 76(W 75))final table'/\
 IndexMeaning final table'(SourceHoistIndex.names sourcePosition sourceNames sourceIndex)/\HoistFrame m final.
Proof.
 induction Trace as[index m Done|index m fuel start returned after final More Heap Call Trace IH];
 intros sourcePosition sourceIndex table sourceNames Position Bound Length State Closed Relation Meaning Sequence.
 - assert(Empty:sourceNames=[]).
   { destruct sourceNames;[reflexivity|cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia]. }
   subst sourceNames;exists table;exact(conj State(conj Relation(conj Meaning(AguaLHoistFrame.refl m)))).
 - destruct sourceNames as[|name rest];[cbn[List.length]in Length;lia|].
   destruct Sequence as[Head Tail];change(FrontNameMeaning m(blockName m base index)name)in Head.
   assert(StateStart:NameLevelState names levels(heap start))by(rewrite Heap;exact State).
   assert(RelationStart:HoistSparseRelation(MemoSchema 76(W 75))(heap start)table)by(rewrite Heap;exact Relation).
   assert(MeaningStart:IndexMeaning(heap start)table sourceIndex)by(rewrite Heap;exact Meaning).
   assert(HeadStart:FrontNameMeaning(heap start)(blockName m base index)name)by(rewrite Heap;exact Head).
   destruct(checker_hoist_ins_source_name names levels fuel start(blockName m base index)name position sourcePosition sourceIndex table returned after
     StateStart Closed RelationStart MeaningStart HeadStart Position Call)
    as[Values[Locals[After[Result[Added[Frame[Workspace Frontier]]]]]]].
   rewrite Heap in Frame.
   assert(Next:U(add index(W 1))=U index+1).
   { rewrite add_unsigned;change((U index+1)mod wordModulus=U index+1);apply Z.mod_small;pose proof(U_range index);pose proof(U_range count);lia. }
   assert(NextBound:U(add index(W 1))<=U count)by(rewrite Next;lia).
   assert(NextLength:Z.of_nat(List.length rest)=U count-U(add index(W 1))).
   { rewrite Next;cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia. }
   assert(Rest:DeclNameSequence(heap after)base(add index(W 1))rest).
   { apply(AguaLHoistNameSequenceFrame.frame names m(heap after)base rest(state_names _ _ _ State)(state_names _ _ _ After)).
     - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
     - exact Tail. }
   destruct(IH sourcePosition(SourceHoistIndex.addFirst sourceIndex name sourcePosition)
     (insertFirst table(blockName m base index)(add position(W 1)))rest Position NextBound NextLength After Closed Result Added Rest)
     as[table'[Last[FinalRelation[FinalMeaning LastFrame]]]].
   exists table';split;[exact Last|split;[exact FinalRelation|split;[exact FinalMeaning|]]].
   exact(AguaLHoistFrame.trans m(heap after)final Frame LastFrame).
Qed.
Theorem checker_hoist_names_go_source names levels fuel s position base count index sourcePosition sourceIndex table sourceNames values final:
 U position=Z.of_nat sourcePosition->U index<=U count->Z.of_nat(List.length sourceNames)=U count-U index->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->DeclNameSequence(heap s)base index sourceNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_names_go"[position;base;count;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\exists table',NameLevelState names levels(heap final)/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)table'/\
 IndexMeaning(heap final)table'(SourceHoistIndex.names sourcePosition sourceNames sourceIndex)/\HoistFrame(heap s)(heap final).
Proof.
 intros Position Bound Length State Closed Relation Meaning Sequence Run.
 destruct(AguaLHoistNamesGo.execution AguaCheckerSourceProgram fuel "hoist_names_go" "hoist_ins" position base count index s values final
   checker_hoist_names_go_lookup Run)as[Values[Locals Trace]].
 split;[exact Values|split;[exact Locals|]].
 exact(checker_hoist_names_trace names levels position base count index(heap s)(heap final)Trace sourcePosition sourceIndex table sourceNames
   Position Bound Length State Closed Relation Meaning Sequence).
Qed.
Print Assumptions checker_hoist_names_go_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistNamesGo.v').write_text(text)
 print('Generated complete source-name correspondence for original hoist_names_go recursion.')
if __name__=='__main__':main()
