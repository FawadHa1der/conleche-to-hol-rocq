#!/usr/bin/env python3
"""Bind actual type-object constructor-ID parsing to exact physical vector publication and arena lifetime."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult ScanCursorNatList AguaLFrontInductiveWorkCode AguaLFrontInductiveIdVector
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecEnvironment AguaLFrontInductiveTypeIdsPublish
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth AguaLFrontInductiveNListIdsExecution
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveNList
 AguaCheckerFrontSubValues AguaCheckerFrontInductiveIds AguaCheckerFrontInductiveFieldPut.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult AguaLFrontInductiveWorkCode AguaLFrontInductiveIdVector
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecEnvironment AguaLFrontInductiveTypeIdsPublish
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth AguaLFrontInductiveNListIdsExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_type_ids_slot:
 indSlotValues(W 0)(W(Z.of_nat(keyCode kCtors)))=[W 5;W 3;W 0].
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_ids_hydration fuel s base position start returned final ids ending:
 RecordOwned(heap s)base(W 11)->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorNatList.scanNatList(frontInput(heap s))start=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;position;W(Z.of_nat(keyCode kCtors));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecPreserved(heap s)(heap final)base/\exists vector,
 IdVector(heap final)vector ids/\readWord(heap final)(tier0 70)(add base(W 3))=vector/\
 readWord(heap final)(tier0 70)(add base(W 4))=W(Z.of_nat(List.length ids))/\
 (forall other,U other<11->W 3<>other->W 4<>other->
 readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros Owned Ready Size Bound Parsed Run.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(Source:ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat start))))=Success ids ending).
 { rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Parsed. }
 destruct(ind_member_leaf_call AguaCheckerSourceProgram fuel "ind_member" s(W 0)base position(W(Z.of_nat(keyCode kCtors)))(W(Z.of_nat start))
 IndLeafIds(W 3)(W 0)returned final checker_inductive_member_lookup checker_inductive_slot_lookup checker_inductive_type_ids_slot Run)
 as[remaining[values[Fuel[Call Returned]]]].
 cbn[indLeafName indLeafArgs indLeafCode]in Call.
 destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact checker_inductive_nlist_lookup|exact Call]|].
 destruct(ind_nlist_ids_execution AguaCheckerSourceProgram remaining "ind_nlist" s(W 0)base(W(Z.of_nat start))(W 3)values final ids ending
 checker_inductive_nlist_lookup checker_nat_list_lookup checker_inductive_ids_lookup checker_inductive_ids_callees
 checker_inductive_field_put_lookup Ready Size Source Call)
 as[Values[Locals[populated[vector[count[Heap[Fresh[Count[PopReady[Segment[Frame[Prefix[Ranges[PointerBound CountBound]]]]]]]]]]]]]].
 rewrite Values in Returned;cbn[hd]in Returned.
 destruct(type_ids_publish(heap s)populated base vector count ids Owned PopReady Segment Frame Prefix Fresh Count Ranges PointerBound CountBound)
 as[Preserved[Vector[Pointer[CountRead Other]]]].
 split;[exact Returned|split;[exact Locals|rewrite Heap;split;[exact Preserved|exists vector;split;[exact Vector|split;[exact Pointer|split;assumption]]]]].
Qed.
Print Assumptions checker_inductive_type_ids_hydration.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeIds.v').write_text(TEXT)
    print('Generated original type-object constructor-ID field hydration with exact publication and lifetime.')

if __name__=='__main__':main()
