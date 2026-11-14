#!/usr/bin/env python3
"""Specialize constructed UTF-8 decoder and validator execution."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Constructed actual UTF-8 decoder and full validator execution,
    followed by the exact source decoder/validUTF8 correspondence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharModel
 AguaLFrontUtf8CharComplete AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation
 AguaLFrontSourceUtf8Char Scan AguaCheckerFrontUtf8Char AguaCheckerFrontUtf8Valid AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharModel
 AguaLFrontUtf8CharComplete AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation
 AguaLFrontSourceUtf8Char.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_utf8_char_complete fuel s index ending:
 U index<U ending ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->U ending+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"utf8_char"[index;ending]s=
 Ok([fst(utf8CharModel(heap s)index ending);snd(utf8CharModel(heap s)index ending)],s).
Proof. apply utf8_char_complete;exact checker_utf8_char_lookup. Qed.
Theorem checker_utf8_char_source_complete fuel s index ending:
 U index<U ending ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->U ending+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"utf8_char"[index;ending]s=
 Ok([fst(sourceCharPair(frontRemaining(heap s)ending index));snd(sourceCharPair(frontRemaining(heap s)ending index))],s).
Proof.
 intros Inside Bound Room;pose proof(checker_utf8_char_complete fuel s index ending Inside Bound Room)as Run.
 destruct(checker_utf8_char_source _ s index ending _ s Inside Bound Room Run)as[Values State].
 rewrite <-Values;exact Run.
Qed.
Theorem checker_utf8_valid_finite s index ending:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->U ending+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(2+List.length(bytes(heap s)243)))
 "utf8_valid"[index;ending]s=Ok([utf8ValidValue(heap s)asciiClasses index ending],s).
Proof.
 apply(utf8_valid_finite AguaCheckerSourceProgram asciiClasses "utf8_valid" "utf8_char");
 [exact checker_utf8_valid_lookup|exact checker_utf8_char_lookup].
Qed.
Theorem checker_utf8_valid_source_finite s index ending:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->U ending+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(2+List.length(bytes(heap s)243)))
 "utf8_valid"[index;ending]s=Ok([if Scan.validUTF8(frontRemaining(heap s)ending index)then W 1 else W 0],s).
Proof.
 intros Bound Room;pose proof(checker_utf8_valid_finite s index ending Bound Room)as Run.
 destruct(checker_utf8_valid_source _ s index ending _ s Bound Room Run)as[Values State].
 rewrite <-Values;exact Run.
Qed.
Print Assumptions checker_utf8_char_source_complete.
Print Assumptions checker_utf8_valid_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontValidationCompletion.v').write_text(TEXT)
    print('Generated complete UTF-8 decoder and validator source results.')


if __name__ == '__main__':
    main()
