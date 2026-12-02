#!/usr/bin/env python3
"""Check the literal installation-entry calls preserve declaration and pin arrays."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
from front_parameter_frame_checker import children


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    bodies = {n: b for n, _, _, b in functions}
    roots = ['tbl_cnt', 'flush_caches', 'scratch_enter', 'iw_reset']
    names, pending = set(roots), list(roots)
    while pending:
        for name in children(bodies[pending.pop()]):
            if name not in names:
                names.add(name)
                pending.append(name)
    selected = ';'.join('"' + name + '"' for name in sorted(names))
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerInstallEntryFrameNames:=[{selected}].
Definition checkerInstallEntryFrameCalls name:=existsb(String.eqb name)checkerInstallEntryFrameNames.
'''
    for array in [67, 128]:
        text += f'''Theorem checker_install_entry_array{array}_safe:
 arrayProgramSafeb {array} checkerInstallEntryFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
'''
    text += '''Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_install_entry_arrays name fuel arguments s values final:
 In name ["tbl_cnt";"flush_caches";"scratch_enter";"iw_reset"]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name arguments s=Ok(values,final)->
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\\
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intros Selected Run;assert(Allowed:checkerInstallEntryFrameCalls name=true).
 { destruct Selected as[<-|[<-|[<-|[<-|Impossible]]]];try contradiction;vm_compute;reflexivity. }
 split.
'''
    for array in [67, 128]:
        text += f''' - exact(call_array_preserved {array} checkerInstallEntryFrameCalls AguaCheckerSourceProgram fuel name arguments s values final
   (array_program_closed {array} checkerInstallEntryFrameCalls AguaCheckerSourceProgram checker_install_entry_array{array}_safe)
   Allowed Run(tier0 {array})eq_refl).
'''
    text += '''Qed.
Theorem checker_install_entry_pin_reads name fuel arguments s values final:
 In name ["tbl_cnt";"flush_caches";"scratch_enter";"iw_reset"]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name arguments s=Ok(values,final)->
 forall index,readWord(heap final)(tier0 128)index=readWord(heap s)(tier0 128)index.
Proof.
 intros Selected Run index;unfold readWord;rewrite(proj2(checker_install_entry_arrays name fuel arguments s values final Selected Run));reflexivity.
Qed.
Print Assumptions checker_install_entry_arrays.
Print Assumptions checker_install_entry_pin_reads.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerInstallEntryArrayFrame.v').write_text(text)
    print('Generated exact installation-entry frame over', len(names), 'original functions; not compiled.')


if __name__ == '__main__':
    main()
