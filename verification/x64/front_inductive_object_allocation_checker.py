#!/usr/bin/env python3
"""Bind actual object sizes and field allocator dispatch to physical block ownership."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

SIZE = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveSlotMeaning
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveSizeMeaning AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL AguaLFrontInductiveSlotMeaning
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveSizeMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_size_definition:AguaCheckerSourceFn@INDEX@=exactIndSize.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_size_lookup:lookup AguaCheckerSourceProgram "ind_size"=Some exactIndSize.
Proof. rewrite <-checker_inductive_size_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_size fuel s kind:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_size"[kind]s=Ok([indSizeValue kind],s).
Proof. apply ind_size_invoke;exact checker_inductive_size_lookup. Qed.
Theorem checker_inductive_size_typed fuel s kind:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_size"
 [W(Z.of_nat(inductiveObjectCode kind))]s=Ok([W(Z.of_nat(inductiveObjectSize kind))],s).
Proof. rewrite checker_inductive_size,ind_size_meaning;reflexivity. Qed.
Print Assumptions checker_inductive_size_typed.
'''

ALLOCATE = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaCheckerSourceProgram AguaCheckerFrontInductiveWorkspace @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_field_alloc_definition:
 AguaCheckerSourceFn@INDEX@=exactIndFieldAlloc "ifr_alloc" "ifl_alloc".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_field_alloc_lookup:
 lookup AguaCheckerSourceProgram "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc").
Proof. rewrite <-checker_inductive_field_alloc_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_field_allocate fuel s kind size returned final:
 WorkReady(heap s)(indFieldAllocArray kind)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"fld_alloc"[kind;size]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\
 U base=U(readWord(heap s)(tier0(indFieldAllocArray kind))(W 0))+1/\
 U(readWord(heap final)(tier0(indFieldAllocArray kind))(W 0))=
 U(readWord(heap s)(tier0(indFieldAllocArray kind))(W 0))+U size/\
 WorkReady(heap final)(indFieldAllocArray kind)/\WorkBlock(heap final)(indFieldAllocArray kind)base size/\
 WordStoreFrame[indFieldAllocArray kind](heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)(indFieldAllocArray kind)(readWord(heap s)(tier0(indFieldAllocArray kind))(W 0)).
Proof.
 apply ind_field_alloc_execution with(recordsName:="ifr_alloc")(listsName:="ifl_alloc");
 [exact checker_inductive_field_alloc_lookup|exact(checker_work_allocate_lookup true)|exact(checker_work_allocate_lookup false)].
Qed.
Print Assumptions checker_inductive_field_allocate.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    args.output.mkdir(parents=True, exist_ok=True)
    for source_name, target, template in [('ind_size', 'AguaCheckerFrontInductiveSize', SIZE),
                                           ('fld_alloc', 'AguaCheckerFrontInductiveFieldAlloc', ALLOCATE)]:
        index = next(i for i, fn in enumerate(functions) if fn[0] == source_name)
        text = template.replace('@PART@', f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@', f'{index:04d}')
        (args.output/(target+'.v')).write_text(text)
    print('Generated exact original object-size and field-allocation block ownership theorems.')

if __name__ == '__main__':
    main()
