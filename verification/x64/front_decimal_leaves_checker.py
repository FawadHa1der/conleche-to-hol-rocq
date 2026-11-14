#!/usr/bin/env python3
"""Specialize exact skip_ws, skip_digits and num_end to the pinned program."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Literal pinned whitespace/digit/decimal-boundary scanner functions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode
  AguaLFrontNumEndCode AguaLFrontSourceSkip AguaLFrontSourceNumEnd
  AguaCheckerSourcePart038 AguaCheckerSourcePart047 AguaCheckerSourceProgram Scan ScanCursor ScanCursorNumber.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode
  AguaLFrontNumEndCode AguaLFrontSourceSkip AguaLFrontSourceNumEnd.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_skip_ws_definition : AguaCheckerSourceFn1506=exactSkip whitespaceClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_skip_digits_definition : AguaCheckerSourceFn1505=exactSkip decimalClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_num_end_definition : AguaCheckerSourceFn1224=exactNumEnd "skip_digits".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_skip_ws_lookup : lookup AguaCheckerSourceProgram "skip_ws"=Some(exactSkip whitespaceClasses).
Proof. rewrite <-checker_skip_ws_definition;vm_compute;reflexivity. Qed.
Theorem checker_skip_digits_lookup : lookup AguaCheckerSourceProgram "skip_digits"=Some(exactSkip decimalClasses).
Proof. rewrite <-checker_skip_digits_definition;vm_compute;reflexivity. Qed.
Theorem checker_num_end_lookup : lookup AguaCheckerSourceProgram "num_end"=Some(exactNumEnd "skip_digits").
Proof. rewrite <-checker_num_end_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_skip_ws_source fuel state index values final :
 Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"skip_ws"[index]state=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursor.skipWs(frontInput(heap state))(Z.to_nat(U index))))] /\ final=state.
Proof.
 apply(skip_source_invoke AguaCheckerSourceProgram fuel whitespaceClasses "skip_ws" Scan.isWs);
 [reflexivity|exact checker_skip_ws_lookup].
Qed.
Theorem checker_skip_digits_source fuel state index values final :
 Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"skip_digits"[index]state=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursor.skipDigits(frontInput(heap state))(Z.to_nat(U index))))] /\ final=state.
Proof.
 apply(skip_source_invoke AguaCheckerSourceProgram fuel decimalClasses "skip_digits" Scan.isDigit);
 [reflexivity|exact checker_skip_digits_lookup].
Qed.
Theorem checker_num_end_source fuel state index values final :
 Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"num_end"[index]state=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorNumber.numEnd(frontInput(heap state))(Z.to_nat(U index))))] /\ final=state.
Proof.
 apply(num_end_source_invoke AguaCheckerSourceProgram fuel "num_end" "skip_digits");
 [exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Print Assumptions checker_skip_ws_source.
Print Assumptions checker_skip_digits_source.
Print Assumptions checker_num_end_source.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontDecimalLeaves.v').write_text(TEXT)
    print('Generated exact pinned whitespace/digit/decimal scanner contracts.')

if __name__=='__main__':
    main()
