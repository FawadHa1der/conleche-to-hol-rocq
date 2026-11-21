#!/usr/bin/env python3
"""Bind original object parsing, source-key history and child allocation ownership."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

CONTROL = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontInductiveObjectCode
 AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectIteration
 AguaCheckerSourceProgram AguaCheckerFrontMember AguaCheckerFrontDecimalLeaves AguaCheckerFrontKeyEnd
 AguaCheckerFrontValueAt AguaCheckerFrontKeyAt AguaCheckerFrontInductiveFieldFrame @PART@.
Import ListNotations X64Words AguaL AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontInductiveObjectCode
 AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectIteration.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_object_definition:AguaCheckerSourceFn@INDEX@=exactIndObject.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_object_lookup:lookup AguaCheckerSourceProgram "ind_obj"=Some exactIndObject.
Proof. rewrite <-checker_inductive_object_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_object_lexical:IndObjectLexicalLookups AguaCheckerSourceProgram.
Proof. constructor;[exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready]. Qed.
Theorem checker_inductive_object_program_closed:WordStoreClosed[70;71]%nat checkerInductiveFieldCalls AguaCheckerSourceProgram.
Proof. apply word_store_program_closed;exact checker_inductive_field_program_safe. Qed.
Theorem checker_inductive_object_member_allowed:checkerInductiveFieldCalls "ind_member"=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_object_iteration fuel s want signal final:
 locals s 3=W(Z.of_nat(wantCode want))->Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectIteration s=Ok(signal,final)->
 IndObjectStepResult AguaCheckerSourceProgram fuel s(memberView(frontInput(heap s))(Z.to_nat(U(locals s 0)))want)signal final.
Proof. apply ind_object_iteration;exact checker_inductive_object_lexical. Qed.
Print Assumptions checker_inductive_object_definition.
Print Assumptions checker_inductive_object_iteration.
'''

ENTRY = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveObjectEntry AguaCheckerSourceProgram AguaCheckerFrontInductiveObject AguaCheckerFrontInductiveFieldFrame.
Import AguaLFrontInductiveObjectEntry.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_object_body fuel s signal final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectBody s=Ok(signal,final)->exists count position,
 IndObjectTrace AguaCheckerSourceProgram(setLoc(setLoc s 0(add(locals s 0)(W 1)))3(W 1))true count signal final/\
 signal=Returned[add(W(Z.of_nat position))(W 1)]/\(position<List.length(frontInput(heap s)))%nat/\
 WordStoreFrame[70;71]%nat(heap s)(heap final).
Proof. apply ind_object_body with(calls:=checkerInductiveFieldCalls);[exact checker_inductive_object_lexical|exact checker_inductive_object_program_closed|exact checker_inductive_object_member_allowed]. Qed.
Print Assumptions checker_inductive_object_body.
Theorem checker_inductive_object_result fuel s start kind base returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[start;kind;base]s=Ok(returned,final)->
 locals final=locals s/\WordStoreFrame[70;71]%nat(heap s)(heap final)/\exists position,
 returned=[add(W(Z.of_nat position))(W 1)]/\(position<List.length(frontInput(heap s)))%nat/\
 U(add(W(Z.of_nat position))(W 1))=Z.of_nat(Datatypes.S position)/\
 Z.of_nat(Datatypes.S position)<wordModulus.
Proof. apply ind_object_result with(calls:=checkerInductiveFieldCalls);[exact checker_inductive_object_lookup|exact checker_inductive_object_lexical|exact checker_inductive_object_program_closed|exact checker_inductive_object_member_allowed]. Qed.
Print Assumptions checker_inductive_object_result.
'''

OWNED = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode
 AguaLFrontInductiveFieldAllocExecution AguaLFrontInductiveSizeCode AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectFlagsOwned AguaLFrontInductiveObjectListAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode
 AguaLFrontInductiveFieldAllocExecution AguaLFrontInductiveSizeCode AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectFlagsOwned AguaLFrontInductiveObjectListAppend.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveObjectAppendOwned AguaCheckerSourceProgram AguaCheckerFrontInductiveFieldAlloc AguaCheckerFrontInductiveWorkspace.
Import AguaLFrontInductiveObjectAppendOwned.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_object_append_owned fuel s signal final:
 WorkReady(heap s)(indFieldAllocArray(locals s 1))->locals s 8=indSizeValue(locals s 1)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectListAppend s=Ok(signal,final)->
 signal=Normal/\exists remaining block allocated values after,
 fuel=Datatypes.S remaining/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"fld_alloc"[locals s 1;indSizeValue(locals s 1)]s=Ok([block],allocated)/\
 let prepared:=indObjectFlagsMemory(heap allocated)(locals s 1)block in
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[locals s 2;locals s 1;block](State prepared(locals s))=Ok(values,after)/\
 U block=U(readWord(heap s)(tier0(indFieldAllocArray(locals s 1)))(W 0))+1/\
 WorkReady prepared(indFieldAllocArray(locals s 1))/\
 WorkBlock prepared(indFieldAllocArray(locals s 1))block(indSizeValue(locals s 1))/\
 U(readWord prepared(tier0(indFieldAllocArray(locals s 1)))(W 0))=
 U(readWord(heap s)(tier0(indFieldAllocArray(locals s 1)))(W 0))+U(indSizeValue(locals s 1))/\
 WordStoreFrame[indFieldAllocArray(locals s 1)](heap s)prepared/\
 WorkPrefix(heap s)prepared(indFieldAllocArray(locals s 1))(readWord(heap s)(tier0(indFieldAllocArray(locals s 1)))(W 0))/\
 (eqb(locals s 1)(W 1)=true->readWord prepared(tier0 70)(add block(W 6))=W 0/\readWord prepared(tier0 70)(add block(W 8))=W 0)/\
 U(locals s 2)<U(hd(W 0)values)/\
 final=setLoc(setLoc(setLoc(setLoc(State(heap after)(locals s))7 block)6(hd(W 0)values))4(add(locals s 4)(W 1)))2(hd(W 0)values).
Proof.
 apply ind_object_append_owned;[exact checker_inductive_field_alloc_lookup|
 exact(checker_work_allocate_lookup true)|exact(checker_work_allocate_lookup false)].
Qed.
Print Assumptions checker_inductive_object_append_owned.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    _,functions=read_program(source)
    index=next(i for i,fn in enumerate(functions) if fn[0]=='ind_obj')
    args.output.mkdir(parents=True,exist_ok=True)
    for name,template in [('AguaCheckerFrontInductiveObject',CONTROL),('AguaCheckerFrontInductiveObjectEntry',ENTRY),('AguaCheckerFrontInductiveObjectAppendOwned',OWNED)]:
        text=template.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
        (args.output/(name+'.v')).write_text(text)
    print('Generated original source object histories, bounded endpoints and fresh child-block ownership.')

if __name__=='__main__':main()
