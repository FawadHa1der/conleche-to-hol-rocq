#!/usr/bin/env python3
"""Specialize the proved finite input budget and canonical actual sub_rec result."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual sub_rec result with the model fuel removed. The finite budget
    is proved from input progress and concrete numeric reader completion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubVal
 AguaLFrontSubRecordExecution AguaLFrontSourceRecordEntry AguaCheckerFrontSubRecord AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubVal
 AguaLFrontSubRecordExecution AguaLFrontSourceRecordEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram recordValue.
Theorem checker_sub_record_canonical fuel s origin kind required values final:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"[origin;kind;required]s=Ok(values,final) ->
 values=recordValue(heap s)origin kind required /\ final=s.
Proof.
 intros Size Run;destruct(checker_sub_record_execution fuel s origin kind required values final Size Run)as[Model Same].
 split;[eapply sub_record_entry_value;[lia|exact Model]|exact Same].
Qed.
Theorem checker_sub_record_finite_model m origin kind required:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 subRecordModel(Datatypes.S(List.length(frontInput m)))(subValSource m)m origin kind required=
 Some(recordValue m origin kind required).
Proof. apply record_value_model. Qed.
Print Assumptions checker_sub_record_canonical.
Print Assumptions checker_sub_record_finite_model.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSubRecordTotal.v').write_text(TEXT)
    print('Generated concrete sub_rec canonical result and finite model budget.')


if __name__ == '__main__':
    main()
