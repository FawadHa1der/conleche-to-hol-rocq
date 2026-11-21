#!/usr/bin/env python3
"""Check real non-declaration frontend calls preserve parameter storage."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

ROOTS = ['front_init', 'apply_nstr', 'apply_nnum', 'apply_level', 'apply_expr',
         'decl_push', 'rec_decl_line']

def children(node):
    if not isinstance(node, list) or not node:
        return []
    direct = [node[2]] if node[0] == 'call' else []
    return direct + [name for child in node[1:] for name in children(child)]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    bodies = {name: body for name, _, _, body in functions}
    selected, pending = set(ROOTS), list(ROOTS)
    while pending:
        for name in children(bodies[pending.pop()]):
            if name not in selected:
                selected.add(name)
                pending.append(name)
    names = ';'.join('"'+name+'"' for name in sorted(selected))
    text = f'''(** Whole transitive source-call footprint, checked by the kernel.
    The generator only selects functions; correctness follows from checking the
    original program's bodies and the recursive interpreter preservation proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLProtectedArray AguaLFrontInitialParams
 AguaLFrontParamPutRoom AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLProtectedArray AguaLFrontInitialParams AguaLFrontParamPutRoom.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerParameterSafeNames:=[{names}].
Definition checkerParameterSafeCalls name:=existsb(String.eqb name)checkerParameterSafeNames.
Theorem checker_parameter_program_safe:
 arrayProgramSafeb 68 checkerParameterSafeCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_parameter_calls_closed:ArrayClosed 68 checkerParameterSafeCalls AguaCheckerSourceProgram.
Proof. apply array_program_closed;exact checker_parameter_program_safe. Qed.
Theorem checker_parameter_array_frame name fuel args s returned final:
 In name checkerParameterSafeNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 words(heap final)(tier0 68)=words(heap s)(tier0 68).
Proof.
 intros Member Run.
 apply(call_array_preserved 68 checkerParameterSafeCalls AguaCheckerSourceProgram fuel name args s returned final
 checker_parameter_calls_closed);[|exact Run|reflexivity].
 unfold checkerParameterSafeCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl].
Qed.
Theorem checker_parameter_ready_preserved name fuel args s returned final:
 In name checkerParameterSafeNames->ParamReady(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->ParamReady(heap final).
Proof.
 intros Member Ready Run;eapply param_ready_array;[exact(checker_parameter_array_frame name fuel args s returned final Member Run)|exact Ready].
Qed.
'''
    for name in ROOTS:
        text += f'''Theorem checker_{name}_parameter_member:In "{name}" checkerParameterSafeNames.
Proof. vm_compute;tauto. Qed.
'''
    text += '''Print Assumptions checker_parameter_array_frame.
Print Assumptions checker_parameter_ready_preserved.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontParameterFrame.v').write_text(text)
    print(f'Generated checked parameter-array preservation for {len(selected)} actual source functions.')

if __name__ == '__main__':
    main()
