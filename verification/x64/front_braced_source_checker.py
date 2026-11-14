#!/usr/bin/env python3
"""Specialize the exact source endpoint of the actual zero-depth braced scanner."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The pinned zero-depth braced scanner executes and returns the exact
    natural source endpoint. Its only size premise is the physical input
    length below the actual word modulus. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontBracedInvocation
 AguaLFrontSourceBraced ScanCursorBraced AguaCheckerFrontBraced AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontBracedInvocation AguaLFrontSourceBraced.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram bracedValue.
Theorem checker_skip_braced_source_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(2+2*List.length(bytes(heap s)243)))
 "skip_braced"[index;W 0]s=
 Ok([W(Z.of_nat(ScanCursorBraced.skipBraced(frontInput(heap s))(Z.to_nat(U index))0))],s).
Proof. intro Size;rewrite checker_skip_braced_finite,braced_value_source_zero by exact Size;reflexivity. Qed.
Print Assumptions checker_skip_braced_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontBracedSource.v').write_text(TEXT)
    print('Generated exact zero-depth source braced scanner execution.')


if __name__ == '__main__':
    main()
