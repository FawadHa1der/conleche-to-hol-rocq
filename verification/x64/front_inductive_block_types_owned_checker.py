#!/usr/bin/env python3
"""Bind original block type-object-field dispatch to ordered typed hydration and physical publication."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult ScanCursorIndTypeList AguaLFrontInductiveSlotCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeVectorOutside
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecListEnvironment
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedOther
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested AguaCheckerFrontInductiveTypeList.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult AguaLFrontInductiveSlotCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeVectorOutside
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecListEnvironment
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedOther.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_block_types_owned_slot:
 indSlotValues(W 4)(W(Z.of_nat(keyCode kTypes)))=[W 7;W 0;W 0].
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_types_owned fuel s base position start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 6)->WorkReady(heap s)71->
 ScanCursorIndTypeList.scanIndTypes(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kTypes));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector,
 U vector=U(readWord(heap s)(tier0 70)(W 0))+1/\Z.of_nat(List.length records)<wordModulus/\
 U base+U(W 6)<=U vector/\U vector-1+11*Z.of_nat(List.length records)<wordModulus/\
 TypeVector(heap final)vector records/\
 readWord(heap final)(tier0 70)(add base(W 0))=vector/\
 readWord(heap final)(tier0 70)(add base(W 1))=W(Z.of_nat(List.length records))/\
 NestedPreserved(heap s)(heap final)base(W 6)/\
 U(readWord(heap final)(tier0 70)(W 0))=U(readWord(heap s)(tier0 70)(W 0))+11*Z.of_nat(List.length records)/\
 (forall other,2<=U other<6->readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros Size Owned Lists Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 4)base position(W(Z.of_nat(keyCode kTypes)))
 (W(Z.of_nat start))(W 0)(W 0)returned final checker_inductive_block_types_owned_slot Run)
 as[Progress[Locals[remaining[vector[count[endpoint[objects[after[Fuel[Child[Returned[CountBound[ObjectBound[Heap[Pointer[CountRead Frame]]]]]]]]]]]]]]]].
 destruct(checker_inductive_type_list_complete(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size(proj1 Owned)Lists Parsed Child)
 as[sourceBase[Values[Base[Vector[LengthBound[ChildPreserved Header]]]]]].
 injection Values as VectorEqual CountEqual EndpointEqual.
 rewrite <-VectorEqual in Vector,Base;rewrite CountEqual in CountRead;rewrite EndpointEqual in Returned.
 change(indFieldArray(W 4))with(tier0 70)in Pointer,CountRead.
 change(add(W 0)(W 1))with(W 1)in CountRead.
 destruct(nested_pair_publish(heap s)(heap after)(W 4)base(W 6)(W 0)vector count Owned ChildPreserved
 ltac:(change(4<>3);lia)ltac:(change(0+2<=6);lia))as[Published Preserved].
 assert(Separate:U base+U(W 6)<=U vector).
 { destruct Owned as[Ready[Positive Span]];rewrite Base;lia. }
 assert(Span:U vector-1+11*Z.of_nat(List.length records)<wordModulus).
 { pose proof(U_range(readWord(heap after)(tier0 70)(W 0)));rewrite Base;lia. }
 split;[exact Returned|split;[exact Locals|exists vector]].
 split;[exact Base|split;[exact LengthBound|split;[exact Separate|split;[exact Span|]]]].
 split.
 - rewrite Heap;exact(type_vector_record_outside _ _ _ _ _ _ Published Vector Separate Span).
 - split;[exact Pointer|split;[exact CountRead|split;[rewrite Heap;exact Preserved|split]]].
   + rewrite Heap,(record_preserved_header _ _ _ _ Published);exact Header.
   + intros other Bound;rewrite Heap;apply(nested_pair_other(heap s)(heap after)(W 4)base(W 6)(W 0)vector count other Owned ChildPreserved).
     * change(4<>3);lia.
     * change(0+2<=6);lia.
     * change(U other<6);lia.
     * intro Equal;apply(f_equal U)in Equal;change(U(W 0))with 0 in Equal;lia.
     * intro Equal;apply(f_equal U)in Equal;change(U(add(W 0)(W 1)))with 1 in Equal;lia.
Qed.
Print Assumptions checker_inductive_block_types_owned.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveBlockTypesOwned.v').write_text(TEXT)
    print('Generated original block types field with exact ordered metadata and enclosing record lifetime.')

if __name__=='__main__':main()
