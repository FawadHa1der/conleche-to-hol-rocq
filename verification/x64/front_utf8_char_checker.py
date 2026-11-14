#!/usr/bin/env python3
"""Specialize the complete UTF8 character decoder to the pinned checker."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned utf8_char: exact literal code and library decoder result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharCode
  AguaLFrontSourceUtf8Char AguaCheckerSourcePart052 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharCode AguaLFrontSourceUtf8Char.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_utf8_char_definition : AguaCheckerSourceFn1665=exactUtf8Char.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_utf8_char_lookup : lookup AguaCheckerSourceProgram "utf8_char"=Some exactUtf8Char.
Proof. rewrite <-checker_utf8_char_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_utf8_char_source fuel state index ending values final :
  U index<U ending -> U ending<=Z.of_nat(List.length(bytes(heap state)243)) -> U ending+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"utf8_char"[index;ending]state=Ok(values,final) ->
  values=[fst(sourceCharPair(frontRemaining(heap state)ending index));
    snd(sourceCharPair(frontRemaining(heap state)ending index))] /\ final=state.
Proof. apply(utf8_char_source_invoke AguaCheckerSourceProgram fuel "utf8_char");exact checker_utf8_char_lookup. Qed.
Print Assumptions checker_utf8_char_source.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontUtf8Char.v').write_text(TEXT)
    print('Generated actual UTF8 character source decoder contract.')

if __name__=='__main__':main()
