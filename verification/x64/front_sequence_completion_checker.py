#!/usr/bin/env python3
"""Specialize complete natural-list and string-scanning helper executions."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Constructed finite executions of the pinned natural-list validator,
    escaped-byte predicate and closing-quote scanner, with exact source results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontNatListTotal
 AguaLFrontNatListInvocationComplete AguaLFrontHasEscapeCode AguaLFrontHasEscapeComplete
 AguaLFrontEscapeLoopCode AguaLFrontStrCloseCode AguaLFrontStrCloseValue AguaLFrontStrCloseInvocation
 AguaLFrontSourceNatListModel ScanCursorNatList ScanCursorEscape ScanCursorStringEnd
 AguaCheckerFrontSubValues AguaCheckerFrontStringScan AguaCheckerFrontDecimalLeaves AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontNatListTotal
 AguaLFrontNatListInvocationComplete AguaLFrontHasEscapeCode AguaLFrontHasEscapeComplete
 AguaLFrontEscapeLoopCode AguaLFrontStrCloseCode AguaLFrontStrCloseValue AguaLFrontStrCloseInvocation
 AguaLFrontSourceNatListModel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_nat_list_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(3+List.length(bytes(heap s)243))%nat)
 "scan_nat_list"[index]s=Ok(natListValue(heap s)index,s).
Proof.
 apply(nat_list_finite AguaCheckerSourceProgram "scan_nat_list" "num_end" "skip_digits");
 [exact checker_nat_list_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_nat_list_source_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(3+List.length(bytes(heap s)243))%nat)
 "scan_nat_list"[index]s=
 Ok(encodeListWords(sourceListWords(ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U index)))),s).
Proof.
 intro Size;pose proof(checker_nat_list_finite s index Size)as Run.
 destruct(checker_nat_list_source _ s index(natListValue(heap s)index)s Size Run)as[Values State].
 rewrite <-Values;exact Run.
Qed.
Theorem checker_has_escape_complete fuel s index ending:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"has_escape"[index;ending]s=
 Ok([hasEscapeValue(heap s)escapeClasses index ending],s).
Proof. apply has_escape_complete;exact checker_has_escape_lookup. Qed.
Theorem checker_has_escape_source_complete fuel s index ending:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"has_escape"[index;ending]s=
 Ok([if ScanCursorEscape.hasEscape(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U ending))then W 1 else W 0],s).
Proof.
 intro Size;pose proof(checker_has_escape_complete fuel s index ending)as Run.
 destruct(checker_has_escape_source _ s index ending[hasEscapeValue(heap s)escapeClasses index ending]s Size Run)
 as[Values State];rewrite <-Values;exact Run.
Qed.
Theorem checker_str_close_finite s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(List.length(bytes(heap s)243))))
 "str_close"[index]s=Ok([strCloseValue(heap s)stringCloseClasses index],s).
Proof. apply str_close_finite;exact checker_str_close_lookup. Qed.
Theorem checker_str_close_source_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(List.length(bytes(heap s)243))))
 "str_close"[index]s=Ok([W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput(heap s))(Z.to_nat(U index))))],s).
Proof.
 intro Size;pose proof(checker_str_close_finite s index)as Run.
 destruct(checker_str_close_source _ s index[strCloseValue(heap s)stringCloseClasses index]s Size Run)as[Values State].
 rewrite <-Values;exact Run.
Qed.
Print Assumptions checker_nat_list_source_finite.
Print Assumptions checker_has_escape_source_complete.
Print Assumptions checker_str_close_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSequenceCompletion.v').write_text(TEXT)
    print('Generated complete natural-list and string-helper execution with source results.')


if __name__ == '__main__':
    main()
