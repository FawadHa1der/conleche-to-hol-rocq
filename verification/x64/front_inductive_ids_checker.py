#!/usr/bin/env python3
"""Bind actual ifl_ids to ordered physical source-ID vectors and allocator lifetime."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsCode
 AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsSource ScanCursorNatList ScanCursorResult
 AguaCheckerSourceProgram AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode AguaCheckerFrontInductiveWorkspace @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsCode
 AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsSource ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_ids_definition:
 AguaCheckerSourceFn@INDEX@=exactIndIds "ifl_alloc" "num_end" "read_nat" "ifl_push".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_ids_lookup:
 lookup AguaCheckerSourceProgram "ifl_ids"=Some(exactIndIds "ifl_alloc" "num_end" "read_nat" "ifl_push").
Proof. rewrite <-checker_inductive_ids_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_ids_callees:
 IndIdsLookups AguaCheckerSourceProgram "num_end" "skip_digits" "read_nat" "ifl_push" "ifl_alloc".
Proof.
 constructor;[exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup|
 exact checker_work_push_lookup|exact(checker_work_allocate_lookup false)].
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_ids_source fuel s start returned final ids ending:
 WorkReady(heap s)71->Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ifl_ids"[start]s=Ok(returned,final)->
 locals final=locals s/\exists base count,returned=[base;count]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 base(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof. apply ind_ids_source with(numName:="num_end")(digitsName:="skip_digits")(readName:="read_nat")(pushName:="ifl_push")(allocate:="ifl_alloc");[exact checker_inductive_ids_lookup|exact checker_inductive_ids_callees]. Qed.
Print Assumptions checker_inductive_ids_source.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    index = next(i for i, fn in enumerate(functions) if fn[0] == 'ifl_ids')
    text = TEXT.replace('@PART@', f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@', f'{index:04d}')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveIds.v').write_text(text)
    print('Generated original ifl_ids source correspondence and physical ordered-ID vector theorem.')

if __name__ == '__main__':
    main()
