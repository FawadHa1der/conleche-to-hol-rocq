#!/usr/bin/env python3
"""Bind exact original recursive slice_has to the checked physical/source scan."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    index = next(i for i, function in enumerate(functions) if function[0] == 'slice_has')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaNameGraph
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLSliceHasTrace AguaLSliceHasMeaning
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLPinVectorMeaning AguaLSliceHasTrace.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_slice_has_definition:AguaCheckerSourceFn{index:04d}=exactSlice "slice_has".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_slice_has_lookup:lookup AguaCheckerSourceProgram "slice_has"=Some(exactSlice "slice_has").
Proof. rewrite <-checker_slice_has_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_slice_has_source graph fuel base count query s values final names name:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector(heap s)base names->FrontNameMeaning(heap s)query name->
 U count=Z.of_nat(List.length names)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"slice_has"[base;count;query;W 0]s=Ok(values,final)->
 final=s/\\values=[if Syntax.Name_mem name names then W 1 else W 0].
Proof.
 exact(AguaLSliceHasMeaning.execution graph AguaCheckerSourceProgram fuel "slice_has" base count query s values final names name
  checker_slice_has_lookup).
Qed.
Print Assumptions checker_slice_has_source.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerSliceHas.v').write_text(text)
    print('Generated exact slice_has lookup and source membership wrapper.')


if __name__ == '__main__':
    main()
