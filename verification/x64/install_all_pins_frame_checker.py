#!/usr/bin/env python3
"""Check actual intern_all_pins preserves prepared declaration and reserved-pin arrays."""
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
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    bodies = {name: body for name, _, _, body in functions}
    names, pending = {'intern_all_pins'}, ['intern_all_pins']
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
Definition checkerInstallAllPinsFrameNames:=[{selected}].
Definition checkerInstallAllPinsFrameCalls name:=existsb(String.eqb name)checkerInstallAllPinsFrameNames.
'''
    for array in [67, 128]:
        text += f'''Theorem checker_install_all_pins_array{array}_safe:
 arrayProgramSafeb {array} checkerInstallAllPinsFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
'''
    text += '''Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_install_all_pins_arrays fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_all_pins"[]s=Ok(values,final)->
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\\
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intro Run;assert(Allowed:checkerInstallAllPinsFrameCalls "intern_all_pins"=true)by(vm_compute;reflexivity).
 split.
'''
    for array in [67, 128]:
        text += f''' - exact(call_array_preserved {array} checkerInstallAllPinsFrameCalls AguaCheckerSourceProgram fuel "intern_all_pins"[]s values final
   (array_program_closed {array} checkerInstallAllPinsFrameCalls AguaCheckerSourceProgram checker_install_all_pins_array{array}_safe)
   Allowed Run(tier0 {array})eq_refl).
'''
    text += '''Qed.
Print Assumptions checker_install_all_pins_arrays.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerInstallAllPinsFrame.v').write_text(text)
    print('Generated complete intern_all_pins frame over', len(names), 'original functions; not compiled.')


if __name__ == '__main__':
    main()
