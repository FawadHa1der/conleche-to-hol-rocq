#!/usr/bin/env python3
"""Specialize the exact validating unescape and Unicode cursor helpers."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned u_next and validating unescape code and invocation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontUNextCode AguaLFrontUNextExecution
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUnescapeCode AguaLFrontUnescapeContracts
  AguaLFrontUnescapeExecution AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescape
  AguaCheckerFrontEscape AguaCheckerFrontUtf8Char AguaCheckerFrontUtf8Valid
  AguaCheckerSourcePart051 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontUNextCode AguaLFrontUNextExecution
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeExecution
  AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescape.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_u_next_definition : AguaCheckerSourceFn1656=exactUNext "byte_in" "hex3".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_u_next_lookup : lookup AguaCheckerSourceProgram "u_next"=Some(exactUNext "byte_in" "hex3").
Proof. rewrite <-checker_u_next_definition;vm_compute;reflexivity. Qed.
Theorem checker_unescape_definition : AguaCheckerSourceFn1658=exactUnescape "utf8_valid" "byte_in" "hex4" "u_next".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_unescape_lookup : lookup AguaCheckerSourceProgram "unescape"=Some(exactUnescape "utf8_valid" "byte_in" "hex4" "u_next").
Proof. rewrite <-checker_unescape_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_u_next_contract : UNextContract AguaCheckerSourceProgram "u_next".
Proof.
  apply(u_next_contract AguaCheckerSourceProgram "u_next" "byte_in" "hex_val" "hex3");
    [exact checker_u_next_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex3_lookup].
Qed.
Theorem checker_utf8_valid_contract : Utf8ValidContract AguaCheckerSourceProgram asciiClasses "utf8_valid".
Proof.
  apply(utf8_valid_contract AguaCheckerSourceProgram asciiClasses "utf8_valid" "utf8_char");
    [exact checker_utf8_valid_lookup|apply utf8_char_contract;exact checker_utf8_char_lookup].
Qed.
Theorem checker_unescape fuel state index ending values final :
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"unescape"[index;ending]state=Ok(values,final) ->
  exists value,values=[value] /\ final=state /\ unescapeModel fuel(heap state)asciiClasses index ending=Some value.
Proof.
  apply(unescape_invoke AguaCheckerSourceProgram fuel asciiClasses "unescape" "utf8_valid" "byte_in" "hex_val" "hex4" "u_next");
    [exact checker_unescape_lookup|exact checker_utf8_valid_contract|exact checker_byte_in_lookup|
    exact checker_hex_val_lookup|exact checker_hex4_lookup|exact checker_u_next_contract].
Qed.
Print Assumptions checker_unescape.
Theorem checker_unescape_source fuel state index ending values final :
  U index<=U ending -> U ending<=Z.of_nat(List.length(bytes(heap state)243)) ->
  Z.of_nat(List.length(bytes(heap state)243))<wordModulus -> U ending+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"unescape"[index;ending]state=Ok(values,final) ->
  values=[if sourceUnescape(heap state)ending index then W 1 else W 0] /\ final=state.
Proof.
  apply(unescape_source_invoke AguaCheckerSourceProgram fuel "unescape" "utf8_valid" "utf8_char"
    "byte_in" "hex_val" "hex4" "hex3" "u_next");
    [exact checker_unescape_lookup|exact checker_utf8_valid_lookup|exact checker_utf8_char_lookup|
     exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex4_lookup|
     exact checker_hex3_lookup|exact checker_u_next_lookup].
Qed.
Print Assumptions checker_unescape_source.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontUnescape.v').write_text(TEXT)
    print('Generated actual validating unescape correspondence.')

if __name__=='__main__':main()
