#!/usr/bin/env python3
"""Specialize constructed full record execution and all eight source record endpoints."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned sub_rec executes on every bounded input, without a
    successful invocation or helper-result premise. All eight source record
    schemas inherit a constructed call and the exact source endpoint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubVal AguaLFrontSourceRecord AguaLFrontSourceRecordEntry
 AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceRecordLoopComplete
 AguaLFrontSourceRecordInvocationComplete AguaCheckerFrontSubRecord AguaCheckerFrontReadNatCode
 AguaCheckerFrontObjectPrefix AguaCheckerFrontMemberCompletion AguaCheckerFrontValueCompletion
 AguaCheckerFrontSubRecordSource AguaCheckerFrontSubRecordSchemas AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubVal AguaLFrontSourceRecord AguaLFrontSourceRecordEntry
 AguaLFrontSourceRecordSchemaDispatch AguaLFrontSourceRecordLoopComplete AguaLFrontSourceRecordInvocationComplete.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram recordValue sourceRecord.
Theorem checker_record_readers_complete m:
 Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
 RecordReadersComplete AguaCheckerSourceProgram "next_member" "sub_val" m.
Proof.
 intro Size;split.
 - intros fuel s index want Heap Enough;rewrite <-Heap.
   apply checker_next_member_complete;rewrite Heap;lia.
 - intros fuel s position key value Heap Enough;rewrite <-Heap.
   apply checker_sub_val_source_complete;rewrite Heap;assumption.
Qed.
Theorem checker_sub_record_complete fuel s origin kind required:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(3*List.length(bytes(heap s)243)+22<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"[origin;kind;required]s=
 Ok(recordValue(heap s)origin kind required,s).
Proof.
 intros Size Enough;apply(source_record_complete AguaCheckerSourceProgram fuel "sub_rec" "next_member" "sub_bit" "sub_val" "read_nat");
 [exact checker_sub_record_lookup|apply checker_sub_record_member;lia|exact checker_sub_bit_lookup|
 apply checker_sub_record_value;exact Size|exact checker_read_nat_lookup|
 apply checker_record_readers_complete;exact Size|lia|exact Enough].
Qed.
Theorem checker_sub_record_finite s origin kind required:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(23+3*List.length(bytes(heap s)243)))"sub_rec"[origin;kind;required]s=
 Ok(recordValue(heap s)origin kind required,s).
Proof. intro Size;apply checker_sub_record_complete;[exact Size|lia]. Qed.
Theorem checker_sub_record_source_finite s origin kind required:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(required<32)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(23+3*List.length(bytes(heap s)243)))"sub_rec"
 [origin;W(Z.of_nat(keyCode kind));W(Z.of_nat required)]s=
 Ok(sourceRecord(heap s)kind required(Z.to_nat(U origin)),s).
Proof.
 intros Size Required;pose proof(checker_sub_record_finite s origin(W(Z.of_nat(keyCode kind)))(W(Z.of_nat required))Size)as Run.
 destruct(checker_sub_record_source _ s origin kind required _ s Size Required Run)as[Values Same].
 rewrite <-Values;exact Run.
Qed.
Theorem checker_sub_record_schema_finite s origin kind:
 RecordKind kind ->Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 exists values,invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(23+3*List.length(bytes(heap s)243)))"sub_rec"
 [origin;W(Z.of_nat(keyCode kind));W(Z.of_nat(recordMask kind))]s=Ok(values,s) /\
 hd(W 0)values=W(Z.of_nat(schemaEnd(frontInput(heap s))kind(Z.to_nat(U origin)))).
Proof.
 intros Kind Size;pose proof(checker_sub_record_source_finite s origin kind(recordMask kind)Size(record_mask_bound kind))as Run.
 eexists;split;[exact Run|].
 exact(proj1(checker_sub_record_schema_endpoint _ s origin kind _ s Kind Size Run)).
Qed.
Print Assumptions checker_sub_record_finite.
Print Assumptions checker_sub_record_source_finite.
Print Assumptions checker_sub_record_schema_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontRecordCompletion.v').write_text(TEXT)
    print('Generated complete actual sub_rec execution and exact source record results.')


if __name__ == '__main__':
    main()
