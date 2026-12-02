#!/usr/bin/env python3
"""Bind the original initialized reserved-name accessor to exact pin readback."""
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
    index = next(i for i, function in enumerate(functions) if function[0] == 'pin_at')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPinAt AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPinAt.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_pin_at_definition:AguaCheckerSourceFn{index:04d}=exactPinAt.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_pin_at_lookup:lookup AguaCheckerSourceProgram "pin_at"=Some exactPinAt.
Proof. rewrite <-checker_pin_at_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_pin_at_source fuel index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_at"[index]s=Ok(values,final)->
 values=[readWord(heap s)(tier0 128)(add(W 1)index)]/\\final=s/\\
 U index<51/\\readWord(heap s)(tier0 128)(W 0)<>W 0.
Proof. intro Run;exact(execution AguaCheckerSourceProgram fuel "pin_at" index s values final checker_pin_at_lookup Run). Qed.
Print Assumptions checker_pin_at_source.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPinAt.v').write_text(text)
    print('Generated exact reserved-name accessor and initialized pin readback.')


if __name__ == '__main__':
    main()
