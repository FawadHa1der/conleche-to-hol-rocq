#!/usr/bin/env python3
"""Prove complete original name indexing equals source buildFrom over the actual selector output."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_index_go')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontDeclPushCode AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLPrepareOutputArray AguaLDeclRowNames
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSourceState AguaLHoistSourceIndex AguaLHoistIndexGo
 AguaCheckerHoistNames AguaCheckerHoistIndexFrame AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontDeclPushCode AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena
 AguaLPrepareOutput AguaLDeclRowNames AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSourceState AguaLHoistSourceIndex AguaLHoistIndexGo.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_index_go_definition:AguaCheckerSourceFn{index:04d}=exactHoistIndexGo "hoist_index_go" "hoist_names".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_index_go_lookup:lookup AguaCheckerSourceProgram "hoist_index_go"=Some(exactHoistIndexGo "hoist_index_go" "hoist_names").
Proof. rewrite <-checker_hoist_index_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul readWord.
'''
 text+=r'''Theorem checker_hoist_index_trace names levels lists graph persistent scratch handles nameHandles levelHandles st declarations out count index m final
 (Trace:IndexRun AguaCheckerSourceProgram "hoist_names" out count index m final):
 forall sourcePosition sourceIndex table output,
 U index=Z.of_nat sourcePosition->U index<=U count->Z.of_nat(List.length output)=U count-U index->
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->nameScratchOpen names=false->ParamReady m->
 FullDeclarationArena levels m declarations->PreparationOutput m out index declarations output->
 HoistSparseRelation(MemoSchema 76(W 75))m table->IndexMeaning m table sourceIndex->
 exists table',HoistSparseRelation(MemoSchema 76(W 75))final table'/\
 IndexMeaning final table'(SourceHoistIndex.buildFrom sourcePosition output sourceIndex)/\HoistFrame m final.
Proof.
 induction Trace as[index m Done|index m fuel start returned after final More Heap Call Trace IH];
 intros sourcePosition sourceIndex table output Position Bound Length State Closed Ready Arena Output Relation Meaning.
 - assert(Empty:output=[]).
   { destruct output;[reflexivity|cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia]. }
   subst output;exists table;exact(conj Relation(conj Meaning(AguaLHoistFrame.refl m))).
 - destruct output as[|declaration rest];[cbn[List.length]in Length;lia|].
   destruct Output as[Head Tail].
   pose proof(proj2 Arena _ _ Head)as Row.
   rewrite Z2Nat.id in Row by exact(proj1(U_range _));rewrite W_U in Row.
   assert(Shared:NameLevelState names levels m)by(exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State))).
   assert(StateStart:NameLevelState names levels(heap start))by(rewrite Heap;exact Shared).
   assert(RelationStart:HoistSparseRelation(MemoSchema 76(W 75))(heap start)table)by(rewrite Heap;exact Relation).
   assert(MeaningStart:IndexMeaning(heap start)table sourceIndex)by(rewrite Heap;exact Meaning).
   assert(RowStart:FullDeclarationRow levels(heap start)(readWord m(tier0 200)(add out index))declaration)by(rewrite Heap;exact Row).
   unfold selectedBase in Call;rewrite decl_lookup_base in Call.
   destruct(checker_hoist_names_source names levels fuel start index(readWord m(tier0 200)(add out index))declaration sourcePosition sourceIndex table returned after
     Position StateStart Closed RelationStart MeaningStart RowStart Call)as[Values[Locals[table1[After[Result[Added Frame]]]]]].
   rewrite Heap in Frame.
   destruct(checker_hoist_index_frame "hoist_names" fuel[index;declRowBase(readWord m(tier0 200)(add out index))]start returned after
     checker_hoist_index_hoist_names_member Call)as[Rows[Params[Workspace[Frontier Bytes]]]];rewrite Heap in Workspace.
   pose proof(hoist_source names levels lists graph persistent scratch m(heap after)handles nameHandles levelHandles st State Frame)as StateAfter.
   pose proof(hoist_parameters m(heap after)Frame Ready)as ReadyAfter.
   pose proof(hoist_declarations names levels lists graph persistent scratch m(heap after)handles nameHandles levelHandles st declarations State Frame Ready Arena)as ArenaAfter.
   pose proof(AguaLPrepareOutputArray.frame rest m(heap after)out(add index(W 1))declarations Workspace Tail)as TailAfter.
   assert(Next:U(add index(W 1))=U index+1).
   { rewrite add_unsigned;change((U index+1)mod wordModulus=U index+1);apply Z.mod_small;pose proof(U_range index);pose proof(U_range count);lia. }
   assert(NextPosition:U(add index(W 1))=Z.of_nat(Datatypes.S sourcePosition))by(rewrite Next,Position,Nat2Z.inj_succ;lia).
   assert(NextBound:U(add index(W 1))<=U count)by(rewrite Next;lia).
   assert(NextLength:Z.of_nat(List.length rest)=U count-U(add index(W 1))).
   { rewrite Next;cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia. }
   destruct(IH(Datatypes.S sourcePosition)(SourceHoistIndex.names sourcePosition(decl_names declaration)sourceIndex)table1 rest
     NextPosition NextBound NextLength StateAfter Closed ReadyAfter ArenaAfter TailAfter Result Added)as[table'[FinalRelation[FinalMeaning LastFrame]]].
   exists table';split;[exact FinalRelation|split;[exact FinalMeaning|exact(AguaLHoistFrame.trans m(heap after)final Frame LastFrame)]].
Qed.
Theorem checker_hoist_index_go_source names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 fuel s out count index sourcePosition sourceIndex table output values final:
 U index=Z.of_nat sourcePosition->U index<=U count->Z.of_nat(List.length output)=U count-U index->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->nameScratchOpen names=false->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)declarations->PreparationOutput(heap s)out index declarations output->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table sourceIndex->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_index_go"[out;count;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\exists table',HoistSparseRelation(MemoSchema 76(W 75))(heap final)table'/\
 IndexMeaning(heap final)table'(SourceHoistIndex.buildFrom sourcePosition output sourceIndex)/\HoistFrame(heap s)(heap final).
Proof.
 intros Position Bound Length State Closed Ready Arena Output Relation Meaning Run.
 destruct(AguaLHoistIndexGo.execution AguaCheckerSourceProgram fuel "hoist_index_go" "hoist_names" out count index s values final
   checker_hoist_index_go_lookup Run)as[Values[Locals Trace]].
 split;[exact Values|split;[exact Locals|]].
 exact(checker_hoist_index_trace names levels lists graph persistent scratch handles nameHandles levelHandles st declarations out count index(heap s)(heap final)
   Trace sourcePosition sourceIndex table output Position Bound Length State Closed Ready Arena Output Relation Meaning).
Qed.
Print Assumptions checker_hoist_index_go_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistIndexGo.v').write_text(text)
 print('Generated complete source buildFrom correspondence for original hoist_index_go recursion.')
if __name__=='__main__':main()
