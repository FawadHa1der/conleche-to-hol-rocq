#!/usr/bin/env python3
"""Specialize complete pinned hints execution and exact direct-source endpoints."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** All three actual hints functions and every nested parser call execute.
    The complete scan returns the exact source validation endpoint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontHintsNumCode AguaLFrontHintsNumComplete
 AguaLFrontHintsObjCode AguaLFrontHintsObjComplete AguaLFrontHintsCode AguaLFrontHintsInvocation
 AguaLFrontSourceHints AguaLFrontSourceSubEnd ScanCursorHints
 AguaCheckerFrontDecimalLeaves AguaCheckerFrontLiterals AguaCheckerFrontKeyEnd AguaCheckerFrontKeyAt AguaCheckerFrontValueAt
 AguaCheckerSourcePart020 AguaCheckerSourcePart046 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontHintsNumCode AguaLFrontHintsNumComplete
 AguaLFrontHintsObjCode AguaLFrontHintsObjComplete AguaLFrontHintsCode AguaLFrontHintsInvocation
 AguaLFrontSourceHints AguaLFrontSourceSubEnd.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hints_num_definition:AguaCheckerSourceFn0640=exactHintsNum "num_end" "skip_ws".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hints_obj_definition:AguaCheckerSourceFn0641=exactHintsObj "key_end" "key_at" "value_at" "hints_num".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hints_definition:AguaCheckerSourceFn1485=exactHints "match_word" "skip_ws" "hints_obj".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hints_num_lookup:lookup AguaCheckerSourceProgram "hints_num"=Some(exactHintsNum "num_end" "skip_ws").
Proof. rewrite <-checker_hints_num_definition;vm_compute;reflexivity. Qed.
Theorem checker_hints_obj_lookup:lookup AguaCheckerSourceProgram "hints_obj"=Some(exactHintsObj "key_end" "key_at" "value_at" "hints_num").
Proof. rewrite <-checker_hints_obj_definition;vm_compute;reflexivity. Qed.
Theorem checker_hints_lookup:lookup AguaCheckerSourceProgram "scan_hints"=Some(exactHints "match_word" "skip_ws" "hints_obj").
Proof. rewrite <-checker_hints_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_hints_num_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))))
 "hints_num"[index]s=Ok([hintsNumValue(heap s)index],s).
Proof. apply(hints_num_complete AguaCheckerSourceProgram fuel "hints_num" "num_end" "skip_digits" "skip_ws");
 [exact checker_hints_num_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_skip_ws_lookup]. Qed.
Theorem checker_hints_obj_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
 "hints_obj"[index]s=Ok([hintsObjValue(heap s)index],s).
Proof. apply(hints_obj_complete AguaCheckerSourceProgram fuel "hints_obj" "key_end" "key_at" "value_at" "hints_num" "num_end" "skip_digits" "skip_ws");
 [exact checker_hints_obj_lookup|exact checker_key_end_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready|
 exact checker_value_at_lookup|exact checker_skip_ws_lookup|exact checker_hints_num_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup]. Qed.
Theorem checker_hints_finite s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 9)"scan_hints"[index]s=Ok([hintsValue(heap s)index],s).
Proof. apply(hints_complete AguaCheckerSourceProgram 9 "scan_hints" "match_word" "hints_obj" "key_end" "key_at" "value_at" "hints_num" "num_end" "skip_digits" "skip_ws");
 [exact checker_hints_lookup|exact checker_match_word_lookup|exact checker_hints_obj_lookup|exact checker_key_end_lookup|
 exact checker_key_at_lookup|exact checker_key_groups_ready|exact checker_value_at_lookup|exact checker_skip_ws_lookup|
 exact checker_hints_num_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|lia]. Qed.
Theorem checker_hints_source_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 9)"scan_hints"[index]s=
 Ok([W(Z.of_nat(readerEnd(ScanCursorHints.scanHints(frontInput(heap s))(Z.to_nat(U index)))))],s).
Proof. intro Size;rewrite checker_hints_finite,hints_source by exact Size;reflexivity. Qed.
Print Assumptions checker_hints_finite.
Print Assumptions checker_hints_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontHints.v').write_text(TEXT)
    print('Generated complete hints execution and exact source endpoint.')


if __name__ == '__main__':
    main()
