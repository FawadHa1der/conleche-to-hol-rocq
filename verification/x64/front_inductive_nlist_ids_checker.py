#!/usr/bin/env python3
"""Connect original constructor-list field parsing to physically published IDs."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult ScanCursorNatList AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveNListIdsSource
 AguaCheckerSourceProgram AguaCheckerFrontSubValues AguaCheckerFrontInductiveFieldPut
 AguaCheckerFrontInductiveNList AguaCheckerFrontInductiveIds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveNListIdsSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_nlist_ids fuel s kind base start offset returned final ids ending:
 U kind<>3->WorkReady(heap s)71->Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
 "ind_nlist"[kind;base;start;W 5;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector count,
 readWord(heap final)(indFieldArray kind)(add base offset)=vector/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=count/\
 U vector=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 vector(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[70;71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof.
 apply ind_nlist_ids_source;[exact checker_inductive_nlist_lookup|exact checker_nat_list_lookup|
 exact checker_inductive_ids_lookup|exact checker_inductive_ids_callees|exact checker_inductive_field_put_lookup].
Qed.
Theorem checker_inductive_type_constructor_ids fuel s base start returned final ids ending:
 WorkReady(heap s)71->Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
 "ind_nlist"[W 0;base;start;W 5;W 3]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector count,
 readWord(heap final)(tier0 70)(add base(W 3))=vector/\
 readWord(heap final)(tier0 70)(add base(W 4))=count/\
 U vector=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 vector(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[70;71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof. apply(checker_inductive_nlist_ids fuel s(W 0)base start(W 3)returned final ids ending);change(0<>3)%Z;discriminate. Qed.
Print Assumptions checker_inductive_nlist_ids.
Print Assumptions checker_inductive_type_constructor_ids.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveNListIds.v').write_text(TEXT)
    print('Generated original constructor-list field publication and physical ordered-ID readback.')

if __name__ == '__main__':
    main()
