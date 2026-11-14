#!/usr/bin/env python3
"""Specialize six accepted sub_rec payloads to exact source record constructors."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact source constructors from accepted actual sub_rec payload words.
    Numeric sentinel exclusion remains explicit and is not a source restriction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceApplicationRecord AguaLFrontSourcePairRecords AguaLFrontSourceTripleRecords
 AguaCheckerFrontSubRecordSource AguaCheckerSourceProgram ScanTypes ScanCursorResult
 ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorNumName ScanCursorLetExpr ScanCursorProjExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_record_application fuel s origin endpoint first second spare0 spare1 final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kApp));W 3]s=Ok([endpoint;first;second;spare0;spare1],final) ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorAppExpr.scanAppExpr(frontInput(heap s))(Z.to_nat(U origin))=
  Success(ERApp(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending) /\ final=s.
Proof.
 intros Size Run Nonzero First Second.
 destruct(checker_sub_record_source fuel s origin kApp 3 [endpoint;first;second;spare0;spare1] final Size ltac:(lia)Run)as[Values Same].
 destruct(AguaLFrontSourceApplicationRecord.application_record(heap s)(Z.to_nat(U origin))endpoint first second spare0 spare1 ltac:(lia)(eq_sym Values)
  Nonzero First Second)as[ending[Read End]].
 exists ending;repeat split;assumption.
Qed.
Theorem checker_record_lambda fuel s origin endpoint first second spare0 spare1 final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kLam));W 15]s=Ok([endpoint;first;second;spare0;spare1],final) ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorLamExpr.scanLamExpr(frontInput(heap s))(Z.to_nat(U origin))=
  Success(ERLam(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending) /\ final=s.
Proof.
 intros Size Run Nonzero First Second.
 destruct(checker_sub_record_source fuel s origin kLam 15 [endpoint;first;second;spare0;spare1] final Size ltac:(lia)Run)as[Values Same].
 destruct(AguaLFrontSourcePairRecords.lambda(heap s)(Z.to_nat(U origin))endpoint first second spare0 spare1 ltac:(lia)(eq_sym Values)
  Nonzero First Second)as[ending[Read End]].
 exists ending;repeat split;assumption.
Qed.
Theorem checker_record_forall_expression fuel s origin endpoint first second spare0 spare1 final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kForallE));W 15]s=Ok([endpoint;first;second;spare0;spare1],final) ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorForallExpr.scanForallExpr(frontInput(heap s))(Z.to_nat(U origin))=
  Success(ERForall(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending) /\ final=s.
Proof.
 intros Size Run Nonzero First Second.
 destruct(checker_sub_record_source fuel s origin kForallE 15 [endpoint;first;second;spare0;spare1] final Size ltac:(lia)Run)as[Values Same].
 destruct(AguaLFrontSourcePairRecords.forall_expression(heap s)(Z.to_nat(U origin))endpoint first second spare0 spare1 ltac:(lia)(eq_sym Values)
  Nonzero First Second)as[ending[Read End]].
 exists ending;repeat split;assumption.
Qed.
Theorem checker_record_numeric_name fuel s origin endpoint first second spare0 spare1 final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kNum));W 3]s=Ok([endpoint;first;second;spare0;spare1],final) ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorNumName.scanNumName(frontInput(heap s))(Z.to_nat(U origin))=
  Success(NRNum(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending) /\ final=s.
Proof.
 intros Size Run Nonzero First Second.
 destruct(checker_sub_record_source fuel s origin kNum 3 [endpoint;first;second;spare0;spare1] final Size ltac:(lia)Run)as[Values Same].
 destruct(AguaLFrontSourcePairRecords.numeric_name(heap s)(Z.to_nat(U origin))endpoint first second spare0 spare1 ltac:(lia)(eq_sym Values)
  Nonzero First Second)as[ending[Read End]].
 exists ending;repeat split;assumption.
Qed.
Theorem checker_record_let_expression fuel s origin endpoint first second third spare final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kLetE));W 27]s=Ok([endpoint;first;second;third;spare],final) ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->third<>W 18446744073709551615 ->
 exists ending,ScanCursorLetExpr.scanLetExpr(frontInput(heap s))(Z.to_nat(U origin))=
  Success(ERLet(Z.to_nat(U first))(Z.to_nat(U third))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending) /\ final=s.
Proof.
 intros Size Run Nonzero First Second Third.
 destruct(checker_sub_record_source fuel s origin kLetE 27 [endpoint;first;second;third;spare] final Size ltac:(lia)Run)as[Values Same].
 destruct(AguaLFrontSourceTripleRecords.let_expression(heap s)(Z.to_nat(U origin))endpoint first second third spare ltac:(lia)(eq_sym Values)
  Nonzero First Second Third)as[ending[Read End]].
 exists ending;repeat split;assumption.
Qed.
Theorem checker_record_projection fuel s origin endpoint first second third spare final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W(Z.of_nat(keyCode kProj));W 7]s=Ok([endpoint;first;second;third;spare],final) ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->third<>W 18446744073709551615 ->
 exists ending,ScanCursorProjExpr.scanProjExpr(frontInput(heap s))(Z.to_nat(U origin))=
  Success(ERProj(Z.to_nat(U first))(Z.to_nat(U third))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending) /\ final=s.
Proof.
 intros Size Run Nonzero First Second Third.
 destruct(checker_sub_record_source fuel s origin kProj 7 [endpoint;first;second;third;spare] final Size ltac:(lia)Run)as[Values Same].
 destruct(AguaLFrontSourceTripleRecords.projection(heap s)(Z.to_nat(U origin))endpoint first second third spare ltac:(lia)(eq_sym Values)
  Nonzero First Second Third)as[ending[Read End]].
 exists ending;repeat split;assumption.
Qed.
Print Assumptions checker_record_projection.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontRecordPayloads.v').write_text(TEXT)
    print('Generated concrete accepted source record payload correspondence.')


if __name__ == '__main__':
    main()
