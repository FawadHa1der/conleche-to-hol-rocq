#!/usr/bin/env python3
"""Specialize full string-token validation to the exact pinned checker."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned scan_string and exact source parser outcomes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode
  AguaLFrontUtf8ValidCode AguaLFrontScanStringCode AguaLFrontScanStringContracts
  AguaLFrontSourceScanString AguaLFrontSourceScanStringReadout AguaLFrontSourceStringOutcomes
  AguaCheckerFrontUnescape AguaCheckerFrontStringScan AguaCheckerSourcePart046 AguaCheckerSourceProgram Scan ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode
  AguaLFrontUtf8ValidCode AguaLFrontScanStringCode AguaLFrontScanStringContracts
  AguaLFrontSourceScanString AguaLFrontSourceScanStringReadout AguaLFrontSourceStringOutcomes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_scan_string_definition : AguaCheckerSourceFn1499=exactScanString "str_close" "has_escape" "unescape" "utf8_valid".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_scan_string_lookup : lookup AguaCheckerSourceProgram "scan_string"=Some(exactScanString "str_close" "has_escape" "unescape" "utf8_valid").
Proof. rewrite <-checker_scan_string_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_scan_close_contract : StrCloseContract AguaCheckerSourceProgram stringCloseClasses "str_close".
Proof. apply str_close_contract;exact checker_str_close_lookup. Qed.
Theorem checker_scan_has_contract : HasEscapeContract AguaCheckerSourceProgram escapeClasses "has_escape".
Proof. apply has_escape_contract;exact checker_has_escape_lookup. Qed.
Theorem checker_scan_unescape_contract : UnescapeContract AguaCheckerSourceProgram asciiClasses "unescape".
Proof. intros fuel state index ending values final;apply checker_unescape. Qed.
Theorem checker_scan_string_source fuel state index values final :
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_string"[index]state=Ok(values,final) ->
  values=[sourceScanString(heap state)index] /\ final=state.
Proof.
  apply(scan_string_source_invoke AguaCheckerSourceProgram fuel "scan_string" "str_close" "has_escape" "unescape" "utf8_valid");
    [exact checker_scan_string_lookup|exact checker_scan_close_contract|exact checker_scan_has_contract|
     exact checker_scan_unescape_contract|exact checker_utf8_valid_contract].
Qed.
Theorem checker_scan_string_success fuel state index cursor final :
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_string"[index]state=Ok([cursor],final) ->
  cursor<>W 0 -> exists output next,
    Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=ScanTypes.ok output(skipn next(frontInput(heap state))) /\
    cursor=W(Z.of_nat next) /\ (Z.to_nat(U index)<next<=List.length(frontInput(heap state)))%nat /\ final=state.
Proof.
  intros Size Run Nonzero;destruct(checker_scan_string_source fuel state index[cursor]final Size Run)as[Values Same].
  injection Values as Value;destruct(source_string_success(heap state)index cursor Value Nonzero)as[output[next[Cursor[Source Bounds]]]].
  exists output,next;auto.
Qed.
Theorem checker_scan_string_failure fuel state index final :
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_string"[index]state=Ok([W 0],final) ->
  (exists tag,Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
    ScanTypes.err tag(skipn(Z.to_nat(U index))(frontInput(heap state)))) /\ final=state.
Proof.
  intros Size Run;destruct(checker_scan_string_source fuel state index[W 0]final Size Run)as[Values Same].
  injection Values as Value;split;[apply source_string_failure;[lia|symmetry;exact Value]|exact Same].
Qed.
Print Assumptions checker_scan_string_source.
Print Assumptions checker_scan_string_success.
Print Assumptions checker_scan_string_failure.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontScanString.v').write_text(TEXT)
    print('Generated actual full string-token validation correspondence.')

if __name__=='__main__':main()
