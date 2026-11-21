#!/usr/bin/env python3
"""Bind actual nested member and complete object-list control to derived physical results."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

OBJECT_LIST = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveObjectListEntry AguaCheckerSourceProgram @PART@.
Import AguaLFrontInductiveObjectListEntry.
Theorem checker_inductive_object_list_definition:AguaCheckerSourceFn@INDEX@=exactIndObjectList.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_object_list_lookup:lookup AguaCheckerSourceProgram "ind_list"=Some exactIndObjectList.
Proof. rewrite <-checker_inductive_object_list_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_object_list_body fuel s signal final:
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectListBody s=Ok(signal,final)->
 U(locals s 0)<U(len8(heap s)243)/\exists b sizeValues sized allocationValues allocated count total ending,
 getZ(bytes(heap s)243)(U(locals s 0))=Some b/\W(UB b)=W 91/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_size"[locals s 1]s=Ok(sizeValues,sized)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"fld_alloc"[locals s 1;W 0](setLoc sized 8(hd(W 0)sizeValues))=Ok(allocationValues,allocated)/\
 IndObjectListTrace AguaCheckerSourceProgram(setLoc(setLoc allocated 3(hd(W 0)allocationValues))2(add(locals s 0)(W 1)))count signal final/\
 signal=Returned[hd(W 0)allocationValues;total;ending]/\total=indObjectCountAfter count(locals s 4).
Proof. apply ind_object_list_body. Qed.
Theorem checker_inductive_object_list_result fuel s start kind returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_list"[start;kind]s=Ok(returned,final)->
 locals final=locals s/\exists base count ending objects,
 returned=[base;count;ending]/\count=indObjectCountAfter objects(W 0)/\
 U count=Z.of_nat objects/\Z.of_nat objects<wordModulus.
Proof. apply ind_object_list_result;exact checker_inductive_object_list_lookup. Qed.
Print Assumptions checker_inductive_object_list_body.
Print Assumptions checker_inductive_object_list_result.
'''

NESTED = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveMemberNestedCall
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListEntry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveMemberNestedCall
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontInductiveMemberNestedResult AguaCheckerSourceProgram
 AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveObjectList.
Import AguaLFrontInductiveMemberNestedResult.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_member_nested_result fuel s kind base position key start offset element returned final:
 indSlotValues kind key=[W 7;offset;element]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"[kind;base;position;key;start]s=Ok(returned,final)->
 U position<U start/\locals final=locals s/\exists remaining vector count ending objects after,
 fuel=Datatypes.S(Datatypes.S remaining)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S remaining))"ind_list"[start;element]s=Ok([vector;count;ending],after)/\
 returned=[ending]/\U count=Z.of_nat objects/\Z.of_nat objects<wordModulus/\
 heap final=indNListIdsMemory(heap after)kind base offset vector count/\
 readWord(heap final)(indFieldArray kind)(add base offset)=vector/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=count/\
 WordStoreFrame[70]%nat(heap after)(heap final).
Proof.
 intro Meaning;apply ind_member_nested_result;
 [exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup|exact Meaning|
 exact checker_inductive_field_put_lookup|exact checker_inductive_object_list_lookup].
Qed.
Print Assumptions checker_inductive_member_nested_result.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    _,functions=read_program(source)
    index=next(i for i,fn in enumerate(functions) if fn[0]=='ind_list')
    args.output.mkdir(parents=True,exist_ok=True)
    for name,template in [('AguaCheckerFrontInductiveObjectList',OBJECT_LIST),('AguaCheckerFrontInductiveMemberNested',NESTED)]:
        text=template.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
        (args.output/(name+'.v')).write_text(text)
    print('Generated exact original nested member/object-list execution, count bound and pointer publication.')

if __name__=='__main__':main()
