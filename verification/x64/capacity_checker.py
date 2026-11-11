#!/usr/bin/env python3
"""Generate the exact capacity-stage instance from the pinned source syntax.

The extracted slot list is untrusted. Rocq checks the complete function body,
program lookup, tail-array coverage, and the source-stage refinement theorem.
"""
import argparse
import hashlib
from pathlib import Path

from embed_checker import read_program

ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source program changed')
    _, functions = read_program(source)
    index, function = next((i, f) for i, f in enumerate(functions) if f[0] == 'cap_check')
    if function[1:3] != ('0%nat', '0%nat'):
        raise ValueError('capacity function signature changed')
    guards = []
    body = function[3]
    while isinstance(body, list) and body[0] == 'seq':
        guards.append(body[1])
        body = body[2]
    if body != ['ret', ['c', '0']] or len(guards) != 186:
        raise ValueError('capacity chain shape changed')
    slots = []
    for guard in guards[:-5]:
        if guard[0] != 'if' or guard[2:] != [['abort', ['c', '576']], 'skip']:
            raise ValueError('not an exact capacity guard')
        kind, comparison, constant, value = guard[1]
        if kind != 'cmp' or comparison != 'ule':
            raise ValueError('not an unsigned capacity comparison')
        cons = value[0] == 'b'
        if cons:
            if value[1] != 'sub' or value[3] != ['c', '18'] or constant != ['c', '2305843009213693934']:
                raise ValueError('not an exact wrapping slot test')
            value = value[2]
        elif constant != ['c', '4611686018427387904']:
            raise ValueError('not an exact ordinary capacity bound')
        if value[0] == 'n64':
            _, array = value
            high = False
        elif value[0] == 'n64t' and value[2] == ['c', '1']:
            _, array, _ = value
            high = True
        else:
            raise ValueError('not an exact slot length')
        slots.append(f'CapacitySlot (Tiered {int(array)}%nat {str(high).lower()}) {str(cons).lower()}')
    text = '''(** The actual pinned source cap_check, including all 181 array/tier
    guards and all five tail guards. Every extraction equation is kernel checked. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCapacityWords AguaLCapacity AguaLCapacityStage
  AguaLCapacityLoader AguaLAbiInitialHeap AguaCheckerTable AguaCheckerAbi AguaCheckerSourceProgram AguaCheckerSourcePart004.
Import ListNotations X64Words AguaL AguaLStage AguaLCapacityWords AguaLCapacity AguaLCapacityStage
  AguaLCapacityLoader AguaLAbiInitialHeap.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    text += 'Definition checkerCapacitySlots : list capacitySlot := [\n  ' + ';\n  '.join(slots) + '].\n'
    text += f'''Theorem checker_capacity_definition :
  AguaCheckerSourceFn{index:04d} = capacityFunction checkerCapacitySlots.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_capacity_lookup :
  lookup AguaCheckerSourceProgram "cap_check" = Some (capacityFunction checkerCapacitySlots).
Proof. rewrite <-checker_capacity_definition; vm_compute; reflexivity. Qed.
Theorem checker_capacity_tail_included : CapacityTailIncluded checkerCapacitySlots.
Proof.
  unfold CapacityTailIncluded.
  repeat (apply Forall_cons; [cbn [checkerCapacitySlots map capacityArray]; simpl; intuition congruence|]).
  constructor.
Qed.
Theorem checker_capacity_stage :
  StageSpec AguaCheckerSourceProgram "cap_check" (CapacityFits checkerCapacitySlots)
    (fun values m => values = [W 0] /\\ CapacitiesN checkerCapacitySlots m).
Proof. apply capacity_stage; [exact checker_capacity_lookup|exact checker_capacity_tail_included]. Qed.
Theorem checker_capacity_memory fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "cap_check" [] s = Ok (values,t) ->
  t=s /\\ CapacitiesW checkerCapacitySlots (heap s).
Proof.
  intro Run; destruct (@capacity_invoke_success AguaCheckerSourceProgram "cap_check"
    checkerCapacitySlots fuel s values t checker_capacity_lookup Run) as [_ Result]; exact Result.
Qed.
Theorem checker_loaded_capacity input pins mode value fuel s values t :
  heap s=setGlobal (initialHeap checkerTable input pins) mode value ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "cap_check" [] s=Ok (values,t) ->
  values=[W 0] /\\ t=s /\\ CapacitiesN checkerCapacitySlots (heap t).
Proof.
  intros Initial Run; destruct (@capacity_invoke_success AguaCheckerSourceProgram "cap_check"
    checkerCapacitySlots fuel s values t checker_capacity_lookup Run) as [Values [Same Bounds]].
  subst t; split; [exact Values|split; [reflexivity|]].
  apply capacities_natural; [exact checker_capacity_tail_included| |exact Bounds].
  rewrite Initial; apply mode_initial_capacity_fit; exact checker_abi_table_valid.
Qed.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerCapacityStage.v').write_text(text)
    print('Generated the exact 181-slot source capacity-stage proof.')


if __name__ == '__main__':
    main()
