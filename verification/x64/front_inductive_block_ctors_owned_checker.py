#!/usr/bin/env python3
"""Bind original block constructor-object-field dispatch to ordered ctord hydration and physical publication."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult ScanCursorIndCtorList AguaLFrontInductiveSlotCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorVectorOutside
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecListEnvironment
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedOther
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested AguaCheckerFrontInductiveCtorList.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult AguaLFrontInductiveSlotCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorVectorOutside
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecListEnvironment
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedOther.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_block_ctors_owned_slot:
 indSlotValues(W 4)(W(Z.of_nat(keyCode kCtors)))=[W 7;W 2;W 1].
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_ctors_owned fuel s base position start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 6)->WorkReady(heap s)71->
 ScanCursorIndCtorList.scanIndCtors(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kCtors));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector,
 U vector=U(readWord(heap s)(tier0 70)(W 0))+1/\Z.of_nat(List.length records)<wordModulus/\
 U base+U(W 6)<=U vector/\U vector-1+10*Z.of_nat(List.length records)<wordModulus/\
 CtorVector(heap final)vector records/\
 readWord(heap final)(tier0 70)(add base(W 2))=vector/\
 readWord(heap final)(tier0 70)(add base(W 3))=W(Z.of_nat(List.length records))/\
 NestedPreserved(heap s)(heap final)base(W 6)/\
 U(readWord(heap final)(tier0 70)(W 0))=U(readWord(heap s)(tier0 70)(W 0))+10*Z.of_nat(List.length records)/\
 (forall other,U other<6->(U other<2\/4<=U other)->readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros Size Owned Lists Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 4)base position(W(Z.of_nat(keyCode kCtors)))
 (W(Z.of_nat start))(W 2)(W 1)returned final checker_inductive_block_ctors_owned_slot Run)
 as[Progress[Locals[remaining[vector[count[endpoint[objects[after[Fuel[Child[Returned[CountBound[ObjectBound[Heap[Pointer[CountRead Frame]]]]]]]]]]]]]]]].
 destruct(checker_inductive_ctor_list_complete(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size(proj1 Owned)Lists Parsed Child)
 as[sourceBase[Values[Base[Vector[LengthBound[ChildPreserved Header]]]]]].
 injection Values as VectorEqual CountEqual EndpointEqual.
 rewrite <-VectorEqual in Vector,Base;rewrite CountEqual in CountRead;rewrite EndpointEqual in Returned.
 change(indFieldArray(W 4))with(tier0 70)in Pointer,CountRead.
 change(add(W 2)(W 1))with(W 3)in CountRead.
 destruct(nested_pair_publish(heap s)(heap after)(W 4)base(W 6)(W 2)vector count Owned ChildPreserved
 ltac:(change(4<>3);lia)ltac:(change(2+2<=6);lia))as[Published Preserved].
 assert(Separate:U base+U(W 6)<=U vector).
 { destruct Owned as[Ready[Positive Span]];rewrite Base;lia. }
 assert(Span:U vector-1+10*Z.of_nat(List.length records)<wordModulus).
 { pose proof(U_range(readWord(heap after)(tier0 70)(W 0)));rewrite Base;lia. }
 split;[exact Returned|split;[exact Locals|exists vector]].
 split;[exact Base|split;[exact LengthBound|split;[exact Separate|split;[exact Span|]]]].
 split.
 - rewrite Heap;exact(ctor_vector_record_outside _ _ _ _ _ _ Published Vector Separate Span).
 - split;[exact Pointer|split;[exact CountRead|split;[rewrite Heap;exact Preserved|split]]].
   + rewrite Heap,(record_preserved_header _ _ _ _ Published);exact Header.
   + intros other Bound Outside;rewrite Heap;apply(nested_pair_other(heap s)(heap after)(W 4)base(W 6)(W 2)vector count other Owned ChildPreserved).
     * change(4<>3);lia.
     * change(2+2<=6);lia.
     * change(U other<6);lia.
     * intro Equal;apply(f_equal U)in Equal;change(U(W 2))with 2 in Equal;lia.
     * intro Equal;apply(f_equal U)in Equal;change(U(add(W 2)(W 1)))with 3 in Equal;lia.
Qed.
Print Assumptions checker_inductive_block_ctors_owned.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveBlockCtorsOwned.v').write_text(TEXT)
    print('Generated original block ctors field with exact ordered metadata and enclosing record lifetime.')

if __name__=='__main__':main()
