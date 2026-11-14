#!/usr/bin/env python3
"""Specialize complete optimized UTF8 validation to the pinned checker."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned utf8_valid: exact literal code and full source validation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8ValidCode
  AguaLFrontSourceUtf8Valid Scan AguaCheckerFrontUtf8Char AguaCheckerSourceData
  AguaCheckerSourcePart052 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8ValidCode AguaLFrontSourceUtf8Valid.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_ascii_classes : AguaCheckerSourceData0007=asciiClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_utf8_valid_definition : AguaCheckerSourceFn1667=exactUtf8Valid asciiClasses "utf8_char".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_utf8_valid_lookup : lookup AguaCheckerSourceProgram "utf8_valid"=Some(exactUtf8Valid asciiClasses "utf8_char").
Proof. rewrite <-checker_utf8_valid_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_utf8_valid_source fuel state index ending values final :
  U ending<=Z.of_nat(List.length(bytes(heap state)243)) -> U ending+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"utf8_valid"[index;ending]state=Ok(values,final) ->
  values=[if Scan.validUTF8(frontRemaining(heap state)ending index)then W 1 else W 0] /\ final=state.
Proof.
  apply(utf8_valid_source_invoke AguaCheckerSourceProgram fuel "utf8_valid" "utf8_char");
    [exact checker_utf8_valid_lookup|exact checker_utf8_char_lookup].
Qed.
Print Assumptions checker_utf8_valid_source.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontUtf8Valid.v').write_text(TEXT)
    print('Generated actual full UTF8 validation contract.')

if __name__=='__main__':main()
