#!/usr/bin/env python3
"""Bind the remaining literal reserved-name workspace blocks to their stores."""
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
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    args.output.mkdir(parents=True, exist_ok=True)
    for tag in ['B', 'C']:
        name = 'nat_op_pins_' + tag.lower()
        stem = 'checker_nat_pins_' + tag.lower()
        index = next(i for i, function in enumerate(functions) if function[0] == name)
        text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLPinVectorWrites AguaLNatPins{tag} AguaCheckerPinAt AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLPinVectorWrites AguaLNatPins{tag}.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem {stem}_definition:AguaCheckerSourceFn{index:04d}=exactPinBlock "pin_at".
Proof. vm_compute;reflexivity. Qed.
Theorem {stem}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some(exactPinBlock "pin_at").
Proof. rewrite <-{stem}_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem {stem}_source fuel base s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[base]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\Writes base 0(pinValues(heap s))(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "{name}" "pin_at" base s values final
  {stem}_lookup checker_pin_at_lookup Run).
Qed.
Print Assumptions {stem}_source.
'''
        (args.output / f'AguaCheckerNatPins{tag}.v').write_text(text)
    print('Generated both remaining literal reserved-name blocks and store traces.')


if __name__ == '__main__':
    main()
