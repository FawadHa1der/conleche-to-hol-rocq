#!/usr/bin/env python3
"""Specialize constructed complete validating-unescape execution."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Constructed execution of the actual bounded escape helpers and
    complete validating unescape, with the exact source result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexModel
 AguaLFrontEscapeLeafComplete AguaLFrontHexComplete AguaLFrontUNextCode AguaLFrontUNextComplete
 AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescapeInvocation
 AguaCheckerFrontEscape AguaCheckerFrontUtf8Char AguaCheckerFrontUtf8Valid AguaCheckerFrontUnescape AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexModel
 AguaLFrontEscapeLeafComplete AguaLFrontHexComplete AguaLFrontUNextCode AguaLFrontUNextComplete
 AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescapeInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_byte_in_complete fuel s index ending:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"byte_in"[index;ending]s=
 Ok([frontByteAt(heap s)ending index],s).
Proof. apply front_byte_complete;exact checker_byte_in_lookup. Qed.
Theorem checker_hex_val_complete fuel s cp:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"hex_val"[cp]s=
 Ok(frontHexResult(frontHexNibble cp),s).
Proof. apply front_hex_value_complete;exact checker_hex_val_lookup. Qed.
Theorem checker_hex3_complete fuel s index ending:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"hex3"[index;ending]s=
 Ok(frontHexResult(frontHex3Model(heap s)ending index),s).
Proof.
 apply(front_hex3_complete AguaCheckerSourceProgram fuel "hex3" "byte_in" "hex_val");
 [exact checker_hex3_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup].
Qed.
Theorem checker_hex4_complete fuel s index ending:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"hex4"[index;ending]s=
 Ok(frontHexResult(frontHex4Model(heap s)ending index),s).
Proof.
 apply(front_hex4_complete AguaCheckerSourceProgram fuel "hex4" "byte_in" "hex_val");
 [exact checker_hex4_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup].
Qed.
Theorem checker_u_next_complete fuel s index ending high:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))))
 "u_next"[index;ending;high]s=Ok([uNextModel(heap s)ending index high],s).
Proof.
 apply(u_next_complete AguaCheckerSourceProgram fuel "u_next" "byte_in" "hex_val" "hex3");
 [exact checker_u_next_lookup|exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex3_lookup].
Qed.
Theorem checker_unescape_source_complete fuel s index ending:
 U index<=U ending ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->U ending+4<wordModulus ->
 (List.length(bytes(heap s)243)+Z.to_nat(U ending-U index)+4<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"unescape"[index;ending]s=
 Ok([if sourceUnescape(heap s)ending index then W 1 else W 0],s).
Proof.
 apply(unescape_source_complete AguaCheckerSourceProgram fuel "unescape" "utf8_valid" "utf8_char"
 "byte_in" "hex_val" "hex4" "hex3" "u_next");
 [exact checker_unescape_lookup|exact checker_utf8_valid_lookup|exact checker_utf8_char_lookup|
 exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex4_lookup|exact checker_hex3_lookup|
 exact checker_u_next_lookup].
Qed.
Theorem checker_unescape_source_finite s index ending:
 U index<=U ending ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->U ending+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(5+2*List.length(bytes(heap s)243)))
 "unescape"[index;ending]s=Ok([if sourceUnescape(heap s)ending index then W 1 else W 0],s).
Proof.
 apply(unescape_source_finite AguaCheckerSourceProgram "unescape" "utf8_valid" "utf8_char"
 "byte_in" "hex_val" "hex4" "hex3" "u_next");
 [exact checker_unescape_lookup|exact checker_utf8_valid_lookup|exact checker_utf8_char_lookup|
 exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex4_lookup|exact checker_hex3_lookup|
 exact checker_u_next_lookup].
Qed.
Print Assumptions checker_u_next_complete.
Print Assumptions checker_unescape_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontUnescapeCompletion.v').write_text(TEXT)
    print('Generated complete validating-unescape execution and source results.')


if __name__ == '__main__':
    main()
