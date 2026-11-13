#!/usr/bin/env python3
"""Specialize actual JSON escape helpers to the pinned source program."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact pinned reader, hex, and escape helper correspondences. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontHexModel
  AguaLFrontHexExecution AguaLFrontEscapeCode AguaLFrontEscapeModel AguaLFrontEscapeSur AguaLFrontEscapeOne
  AguaCheckerSourcePart004 AguaCheckerSourcePart015 AguaCheckerSourcePart019 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontHexModel
  AguaLFrontHexExecution AguaLFrontEscapeCode AguaLFrontEscapeModel AguaLFrontEscapeSur AguaLFrontEscapeOne.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_byte_in_definition : AguaCheckerSourceFn0132=exactFrontByteIn.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_byte_in_lookup : lookup AguaCheckerSourceProgram "byte_in"=Some(exactFrontByteIn).
Proof. rewrite <-checker_byte_in_definition;vm_compute;reflexivity. Qed.
Theorem checker_hex_val_definition : AguaCheckerSourceFn0637=exactFrontHexValue.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hex_val_lookup : lookup AguaCheckerSourceProgram "hex_val"=Some(exactFrontHexValue).
Proof. rewrite <-checker_hex_val_definition;vm_compute;reflexivity. Qed.
Theorem checker_hex3_definition : AguaCheckerSourceFn0635=exactFrontHex3 "byte_in" "hex_val".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hex3_lookup : lookup AguaCheckerSourceProgram "hex3"=Some(exactFrontHex3 "byte_in" "hex_val").
Proof. rewrite <-checker_hex3_definition;vm_compute;reflexivity. Qed.
Theorem checker_hex4_definition : AguaCheckerSourceFn0636=exactFrontHex4 "byte_in" "hex_val".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hex4_lookup : lookup AguaCheckerSourceProgram "hex4"=Some(exactFrontHex4 "byte_in" "hex_val").
Proof. rewrite <-checker_hex4_definition;vm_compute;reflexivity. Qed.
Theorem checker_esc_sur_definition : AguaCheckerSourceFn0488=exactEscapeSur "byte_in" "hex3".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_esc_sur_lookup : lookup AguaCheckerSourceProgram "esc_sur"=Some(exactEscapeSur "byte_in" "hex3").
Proof. rewrite <-checker_esc_sur_definition;vm_compute;reflexivity. Qed.
Theorem checker_esc_one_definition : AguaCheckerSourceFn0487=exactEscapeOne "byte_in" "hex4" "esc_sur".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_esc_one_lookup : lookup AguaCheckerSourceProgram "esc_one"=Some(exactEscapeOne "byte_in" "hex4" "esc_sur").
Proof. rewrite <-checker_esc_one_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_byte_in fuel state index ending values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "byte_in" [index;ending] state=Ok(values,final) ->
  values=[frontByteAt (heap state) ending index] /\ final=state.
Proof. apply front_byte_in_invoke;exact checker_byte_in_lookup. Qed.
Theorem checker_hex_val fuel state cp values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "hex_val" [cp] state=Ok(values,final) ->
  values=frontHexResult(frontHexNibble cp) /\ final=state.
Proof. apply front_hex_value_invoke;exact checker_hex_val_lookup. Qed.
Theorem checker_hex3 fuel state index ending values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "hex3" [index;ending] state=Ok(values,final) ->
  values=frontHexResult(frontHex3Model (heap state) ending index) /\ final=state.
Proof.
  apply(front_hex3_invoke AguaCheckerSourceProgram fuel "hex3" "byte_in" "hex_val");
    [exact checker_hex3_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup].
Qed.
Theorem checker_hex4 fuel state index ending values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "hex4" [index;ending] state=Ok(values,final) ->
  values=frontHexResult(frontHex4Model (heap state) ending index) /\ final=state.
Proof.
  apply(front_hex4_invoke AguaCheckerSourceProgram fuel "hex4" "byte_in" "hex_val");
    [exact checker_hex4_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup].
Qed.
Theorem checker_esc_sur fuel state index ending high values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "esc_sur" [index;ending;high] state=Ok(values,final) ->
  values=[fst(escapeSurModel (heap state) ending index high);snd(escapeSurModel (heap state) ending index high)] /\ final=state.
Proof.
  apply(escape_sur_invoke AguaCheckerSourceProgram fuel "esc_sur" "byte_in" "hex_val" "hex3");
    [exact checker_esc_sur_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex3_lookup].
Qed.
Theorem checker_esc_one fuel state index ending values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "esc_one" [index;ending] state=Ok(values,final) ->
  values=escapeOneModel (heap state) ending index /\ final=state.
Proof.
  apply(escape_one_invoke AguaCheckerSourceProgram fuel "esc_one" "byte_in" "hex_val" "hex3" "hex4" "esc_sur");
    [exact checker_esc_one_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup|
     exact checker_hex3_lookup|exact checker_hex4_lookup|exact checker_esc_sur_lookup].
Qed.
Print Assumptions checker_byte_in.
Print Assumptions checker_hex_val.
Print Assumptions checker_hex3.
Print Assumptions checker_hex4.
Print Assumptions checker_esc_sur.
Print Assumptions checker_esc_one.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontEscape.v').write_text(TEXT)
    print('Generated actual reader, hex, and escape refinements.')

if __name__=='__main__':main()
