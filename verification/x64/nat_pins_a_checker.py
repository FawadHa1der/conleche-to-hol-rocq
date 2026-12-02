#!/usr/bin/env python3
"""Bind the first actual reserved-name workspace block to its checked stores."""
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
    index = next(i for i, function in enumerate(functions) if function[0] == 'nat_op_pins_a')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLPinVectorWrites AguaLNatPinsA AguaCheckerPinAt AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLPinVectorWrites AguaLNatPinsA.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_nat_pins_a_definition:AguaCheckerSourceFn{index:04d}=exactPinBlock "pin_at".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_nat_pins_a_lookup:lookup AguaCheckerSourceProgram "nat_op_pins_a"=Some(exactPinBlock "pin_at").
Proof. rewrite <-checker_nat_pins_a_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_nat_pins_a_source fuel base s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins_a"[base]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\Writes base 0(pinValues(heap s))(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "nat_op_pins_a" "pin_at" base s values final
  checker_nat_pins_a_lookup checker_pin_at_lookup Run).
Qed.
Print Assumptions checker_nat_pins_a_source.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatPinsA.v').write_text(text)
    print('Generated actual first reserved-name block and checked workspace-store trace.')


if __name__ == '__main__':
    main()
