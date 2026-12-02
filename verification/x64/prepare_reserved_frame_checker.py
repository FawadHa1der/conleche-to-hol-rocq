#!/usr/bin/env python3
"""Check complete preparation preserves reserved pin cells and the scratch flag."""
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
    selected, pending = {'prepare_prelude'}, ['prepare_prelude']
    while pending:
        for name in children(bodies[pending.pop()]):
            if name not in selected:
                selected.add(name)
                pending.append(name)
    names = ';'.join('"' + name + '"' for name in sorted(selected))
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerPrepareReservedFrameNames:=[{names}].
Definition checkerPrepareReservedFrameCalls name:=existsb(String.eqb name)checkerPrepareReservedFrameNames.
Theorem checker_prepare_reserved_array_safe:
 arrayProgramSafeb 128 checkerPrepareReservedFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_reserved_flag_safe:
 AguaLProtectedControlCell.controlProgramSafeb(W 1)checkerPrepareReservedFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_reserved_allowed:checkerPrepareReservedFrameCalls "prepare_prelude"=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_prepare_reserved_frame fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s=Ok(values,final)->
 words(heap final)(tier0 128)=words(heap s)(tier0 128)/\\
 readWord(heap final)(tier0 1)(W 1)=readWord(heap s)(tier0 1)(W 1).
Proof.
 intro Run;split.
 - exact(call_array_preserved 128 checkerPrepareReservedFrameCalls AguaCheckerSourceProgram fuel "prepare_prelude"[]s values final
   (array_program_closed 128 checkerPrepareReservedFrameCalls AguaCheckerSourceProgram checker_prepare_reserved_array_safe)
   checker_prepare_reserved_allowed Run(tier0 128)eq_refl).
 - exact(AguaLProtectedControlCell.call_control_preserved(W 1)checkerPrepareReservedFrameCalls AguaCheckerSourceProgram fuel
   "prepare_prelude"[]s values final(AguaLProtectedControlCell.control_program_closed(W 1)checkerPrepareReservedFrameCalls
    AguaCheckerSourceProgram checker_prepare_reserved_flag_safe)checker_prepare_reserved_allowed Run).
Qed.
Print Assumptions checker_prepare_reserved_frame.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPrepareReservedFrame.v').write_text(text)
    print('Generated complete preparation frame over', len(selected), 'original functions; not compiled.')


if __name__ == '__main__':
    main()
