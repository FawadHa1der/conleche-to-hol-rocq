#!/usr/bin/env python3
"""Bind the actual inductive member dispatcher and all seven leaf routes to source payloads."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

TEMPLATE_0 = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCallReframe AguaLFrontKeyOracle AguaLFrontInductiveSlotMeaning
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf
 AguaCheckerSourceProgram AguaCheckerFrontInductiveSlot @PART@.
Import ListNotations X64Words AguaL AguaLStage AguaLCallReframe AguaLFrontKeyOracle AguaLFrontInductiveSlotMeaning
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_member_definition:AguaCheckerSourceFn@INDEX@=exactIndMember.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_member_lookup:lookup AguaCheckerSourceProgram "ind_member"=Some exactIndMember.
Proof. rewrite <-checker_inductive_member_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_member_leaf fuel s kind base position key start leaf offset element:
 indSlotValues kind key=[indLeafCode leaf;offset;element]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
 "ind_member"[kind;base;position;key;start]s=
 firstCallResult(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))
 (indLeafName leaf)(indLeafArgs leaf kind base position start offset)s).
Proof. apply ind_member_leaf_run;[exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup]. Qed.
Theorem checker_inductive_member_typed_leaf fuel s kind base position key start leaf offset element:
 inductiveSlotWords kind key=[indLeafCode leaf;offset;element]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
 "ind_member"[W(Z.of_nat(inductiveObjectCode kind));base;position;W(Z.of_nat(keyCode key));start]s=
 firstCallResult(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))
 (indLeafName leaf)(indLeafArgs leaf(W(Z.of_nat(inductiveObjectCode kind)))base position start offset)s).
Proof. intro Meaning;apply checker_inductive_member_leaf with(element:=element);rewrite inductive_slot_meaning;exact Meaning. Qed.
Print Assumptions checker_inductive_member_leaf.
Print Assumptions checker_inductive_member_typed_leaf.
'''

TEMPLATE_1 = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontInductiveNumCode AguaLFrontInductiveNumSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth
 ScanCursorResult ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontInductiveNumCode AguaLFrontInductiveNumSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveMemberNatural AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveNum AguaCheckerFrontSlotNat AguaCheckerFrontReadNatCode AguaCheckerFrontDecimalLeaves.
Import AguaLFrontInductiveMemberNatural.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_member_natural_source fuel s kind base position key index leaf offset element returned final value ending:
 (leaf=IndLeafNatural\/leaf=IndLeafOptional)->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->
Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success value ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"[kind;base;W(Z.of_nat position);key;W(Z.of_nat index)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 heap final=indNumMemory(heap s)kind base(indLeafCode leaf)offset(W(Z.of_nat value)).
Proof. intros Cases Meaning;apply ind_member_natural_source with(element:=element);[exact Cases|exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup|exact Meaning|exact checker_inductive_num_lookup|exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_member_natural_source.
'''

TEMPLATE_2 = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontBoolCode AguaLFrontMatchCode
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontBoolCode AguaLFrontMatchCode
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveMemberBool AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveBool AguaCheckerFrontLiterals.
Import AguaLFrontInductiveMemberBool.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_member_bool_source fuel s kind base position key start leaf offset element returned final flag ending:
 (leaf=IndLeafBool\/leaf=IndLeafDropBool)->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->
Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U start))=Success flag ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 heap final=indBoolMemory(heap s)kind base(indLeafCode leaf)offset flag.
Proof. intros Cases Meaning;apply ind_member_bool_source with(element:=element);[exact Cases|exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup|exact Meaning|exact checker_inductive_bool_lookup|exact checker_scan_bool_lookup|exact checker_match_lit_lookup|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_member_bool_source.
'''

TEMPLATE_3 = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorResult ScanCursorNatList
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceConstantPayload
 AguaLFrontInductiveNListCode AguaLFrontInductiveNListPointer AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth.
Import ListNotations X64Words AguaL AguaLFrontInputList ScanCursorResult
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceConstantPayload
 AguaLFrontInductiveNListCode AguaLFrontInductiveNListPointer AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveMemberNListPointer AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveNList AguaCheckerFrontSubValues AguaCheckerFrontDecimalLeaves.
Import AguaLFrontInductiveMemberNListPointer.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition indPointerLeaf:=AguaLFrontInductiveMemberNListPointer.indPointerLeaf.
Theorem checker_inductive_member_nlist_pointer fuel s kind base position key start keep offset element returned final ids ending:
 indSlotValues kind key=[indLeafCode(indPointerLeaf keep);offset;element]->
Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 heap final=indNListPointerMemory(heap s)kind base offset keep start/\ListPointer(heap final)start ids.
Proof. intro Meaning;apply ind_member_nlist_pointer with(element:=element);[exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup|exact Meaning|exact checker_inductive_nlist_lookup|exact checker_nat_list_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_member_nlist_pointer.
'''

TEMPLATE_4 = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult ScanCursorNatList AguaLFrontNatListCode AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsNumber AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsExecution
 AguaLFrontInductiveNListIdsReadback AguaLFrontInductiveNListIdsSource
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf
 AguaLFrontInductiveMemberDepth AguaLFrontInductiveMemberIdsKind.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult AguaLFrontNatListCode AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsNumber AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsExecution
 AguaLFrontInductiveNListIdsReadback AguaLFrontInductiveNListIdsSource
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf
 AguaLFrontInductiveMemberDepth AguaLFrontInductiveMemberIdsKind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveMemberNListIds AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveNList AguaCheckerFrontSubValues AguaCheckerFrontInductiveIds.
Import AguaLFrontInductiveMemberNListIds.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_member_nlist_ids_source fuel s kind base position key start offset element returned final ids ending:
 indSlotValues kind key=[W 5;offset;element]->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector count,
 readWord(heap final)(indFieldArray kind)(add base offset)=vector/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=count/\
 U vector=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 vector(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[70;71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof. intro Meaning;apply ind_member_nlist_ids_source with(element:=element);[exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup|exact Meaning|exact checker_inductive_nlist_lookup|exact checker_nat_list_lookup|exact checker_inductive_ids_lookup|exact checker_inductive_ids_callees|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_member_nlist_ids_source.
'''

TARGETS = [('AguaCheckerFrontInductiveMember', 'TEMPLATE_0'), ('AguaCheckerFrontInductiveMemberNatural', 'TEMPLATE_1'), ('AguaCheckerFrontInductiveMemberBool', 'TEMPLATE_2'), ('AguaCheckerFrontInductiveMemberNListPointer', 'TEMPLATE_3'), ('AguaCheckerFrontInductiveMemberNListIds', 'TEMPLATE_4')]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    _,functions=read_program(source)
    index=next(i for i,fn in enumerate(functions) if fn[0]=='ind_member')
    args.output.mkdir(parents=True,exist_ok=True)
    for name,template_name in TARGETS:
        text=globals()[template_name].replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
        (args.output/(name+'.v')).write_text(text)
    print('Generated exact original member dispatcher and seven source-payload reader routes.')

if __name__=='__main__':main()
