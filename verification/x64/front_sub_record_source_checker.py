#!/usr/bin/env python3
"""Specialize complete actual sub_rec source-state and numeric payload correspondence."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned sub_rec simulates the complete typed source record
    loop. Payload words, numeric sentinel and raw string intervals stay exact. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontReadNatExecution AguaLFrontSourceSlotNat AguaLFrontSourceReadModel
 AguaLFrontSourceRecordEntry AguaLFrontSourceRecord AguaCheckerFrontSubRecordTotal
 AguaCheckerFrontReadNatCode AguaCheckerSourceProgram ScanCursorWord.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontReadNatExecution AguaLFrontSourceSlotNat AguaLFrontSourceReadModel
 AguaLFrontSourceRecordEntry AguaLFrontSourceRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram sourceRecord.
Theorem checker_sub_record_source fuel s origin kind required values final:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(required<32)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kind));W(Z.of_nat required)]s=Ok(values,final) ->
 values=sourceRecord(heap s)kind required(Z.to_nat(U origin)) /\ final=s.
Proof.
 intros Size Required Run;destruct(checker_sub_record_canonical fuel s origin
 (W(Z.of_nat(keyCode kind)))(W(Z.of_nat required))values final Size Run)as[Values Same].
 rewrite record_value_source in Values by assumption||lia;auto.
Qed.
Theorem checker_record_numeric_payload fuel s position index value final:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 numberSlot(frontInput(heap s))position index<>O ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"
 [W(Z.of_nat index);W(Z.of_nat(numberSlot(frontInput(heap s))position index))]s=Ok([value],final) ->
 value<>W 18446744073709551615 ->
 (numberSlot(frontInput(heap s))position index-index<=18)%nat /\
 Z.to_nat(U value)=ScanCursorWord.readNatAt(frontInput(heap s))index(numberSlot(frontInput(heap s))position index) /\final=s.
Proof.
 intros Size Nonzero Run Accepted;destruct(read_nat_invoke AguaCheckerSourceProgram fuel "read_nat" s
 (W(Z.of_nat index))(W(Z.of_nat(numberSlot(frontInput(heap s))position index)))[value]final checker_read_nat_lookup Run)
 as[result[Model[Values Same]]].
 injection Values as Value;subst result;destruct(slot_payload_source fuel(heap s)position index value Size Nonzero Model Accepted);
 repeat split;assumption.
Qed.
Print Assumptions checker_sub_record_source.
Print Assumptions checker_record_numeric_payload.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSubRecordSource.v').write_text(TEXT)
    print('Generated concrete source record-loop and numeric payload correspondence.')


if __name__ == '__main__':
    main()
