#!/usr/bin/env python3
"""Specialize both optimized string-scanning helpers to the pinned checker."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned has_escape and str_close: literal syntax, exact source results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontEscapeLoopCode
  AguaLFrontHasEscapeCode AguaLFrontStrCloseCode AguaLFrontSourceHasEscape AguaLFrontSourceStrClose
  ScanCursorEscape ScanCursorStringEnd AguaCheckerSourceData AguaCheckerSourcePart019
  AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontEscapeLoopCode
  AguaLFrontHasEscapeCode AguaLFrontStrCloseCode AguaLFrontSourceHasEscape AguaLFrontSourceStrClose.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_string_close_classes : AguaCheckerSourceData0002=stringCloseClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_has_escape_definition : AguaCheckerSourceFn0616=exactHasEscape escapeClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_str_close_definition : AguaCheckerSourceFn1542=exactStrClose stringCloseClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_has_escape_lookup : lookup AguaCheckerSourceProgram "has_escape"=Some(exactHasEscape escapeClasses).
Proof. rewrite <-checker_has_escape_definition;vm_compute;reflexivity. Qed.
Theorem checker_str_close_lookup : lookup AguaCheckerSourceProgram "str_close"=Some(exactStrClose stringCloseClasses).
Proof. rewrite <-checker_str_close_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_has_escape_source fuel state index ending values final :
  Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"has_escape"[index;ending]state=Ok(values,final) ->
  values=[if ScanCursorEscape.hasEscape(frontInput(heap state))(Z.to_nat(U index))(Z.to_nat(U ending))then W 1 else W 0] /\
  final=state.
Proof. apply(has_escape_source_invoke AguaCheckerSourceProgram fuel "has_escape");exact checker_has_escape_lookup. Qed.
Theorem checker_str_close_source fuel state index values final :
  Z.of_nat(List.length(bytes(heap state)243))<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_close"[index]state=Ok(values,final) ->
  values=[W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput(heap state))(Z.to_nat(U index))))] /\ final=state.
Proof. apply(str_close_source_invoke AguaCheckerSourceProgram fuel "str_close");exact checker_str_close_lookup. Qed.
Print Assumptions checker_has_escape_source.
Print Assumptions checker_str_close_source.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned checker program changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontStringScan.v').write_text(TEXT)
    print('Generated exact actual string scanning helper contracts.')

if __name__ == '__main__':
    main()
