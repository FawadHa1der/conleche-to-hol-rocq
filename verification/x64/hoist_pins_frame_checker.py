#!/usr/bin/env python3
"""Check pin-array retention over the already frozen full ground-hoist closure."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    text = r'''From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLArenaNameStores AguaLRomNamesPins AguaLProtectedArray
 AguaLHoistPinNamesFrame AguaCheckerHoistEffects AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLArenaNameStores AguaLRomNamesPins AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_pins_safe:arrayProgramSafeb 128 checkerHoistCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_hoist_pins_frame name fuel args s values final:
 In name checkerHoistNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intros Member Run;assert(Allowed:checkerHoistCalls name=true).
 { unfold checkerHoistCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }
 exact(call_array_preserved 128 checkerHoistCalls AguaCheckerSourceProgram fuel name args s values final
  (array_program_closed 128 checkerHoistCalls AguaCheckerSourceProgram checker_hoist_pins_safe)Allowed Run(tier0 128)eq_refl).
Qed.
Theorem checker_hoist_pins_names names name fuel args s values final base pins:
 In name checkerHoistNames->NameStores names(heap s)->NamesPinned(heap s)base pins->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 NamesPinned(heap final)base pins.
Proof.
 intros Member Names Pins Run.
 exact(AguaLHoistPinNamesFrame.ordered names(heap s)(heap final)base pins Names
  (proj2(checker_hoist_source_frame name fuel args s values final Member Run))
  (checker_hoist_pins_frame name fuel args s values final Member Run)Pins).
Qed.
Print Assumptions checker_hoist_pins_names.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistPinsFrame.v').write_text(text)
    print('Generated whole-hoist pin-array and ordered name retention.')


if __name__ == '__main__':
    main()
