#!/usr/bin/env python3
"""Specialize actual sub_rec endpoints to all eight direct Fast source schemas."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The pinned sub_rec endpoint is the exact direct source schema
    endpoint. This does not identify numeric sentinel payloads with source Nat. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceRecordSchemaDispatch AguaCheckerFrontSubRecordSource AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceRecordSchemaDispatch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_sub_record_schema_endpoint fuel s origin kind values final:
 RecordKind kind ->Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kind));W(Z.of_nat(recordMask kind))]s=Ok(values,final) ->
 hd(W 0)values=W(Z.of_nat(schemaEnd(frontInput(heap s))kind(Z.to_nat(U origin)))) /\ final=s.
Proof.
 intros Kind Size Run;destruct(checker_sub_record_source fuel s origin kind(recordMask kind)values final
 Size(record_mask_bound kind)Run)as[Values Same].
 rewrite Values,schema_endpoint by exact Kind;auto.
Qed.
Print Assumptions checker_sub_record_schema_endpoint.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSubRecordSchemas.v').write_text(TEXT)
    print('Generated concrete eight-schema source endpoint correspondence.')


if __name__ == '__main__':
    main()
