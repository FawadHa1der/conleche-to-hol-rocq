#!/usr/bin/env python3
"""Literal match_lit/match_word, Boolean and binder-info source equivalence."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Four exact pinned lexical functions, both ROM tables, and complete
    natural source-result correspondence without extra lookahead room. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode AguaLFrontMatchTotal
 AguaLFrontBoolCode AguaLFrontBoolExecution AguaLFrontBinderCode AguaLFrontBinderExecution
 AguaLFrontSourceBool AguaLFrontSourceBinder ScanCursorBinderInfo
 AguaCheckerSourcePart032 AguaCheckerSourcePart046 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode AguaLFrontMatchTotal
 AguaLFrontBoolCode AguaLFrontBoolExecution AguaLFrontBinderCode AguaLFrontBinderExecution
 AguaLFrontSourceBool AguaLFrontSourceBinder.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_match_lit_definition :AguaCheckerSourceFn1024=exactMatch boolLiteralBytes.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_match_word_definition :AguaCheckerSourceFn1025=exactMatch wordLiteralBytes.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_scan_binder_definition :AguaCheckerSourceFn1482=exactBinder "match_word".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_scan_bool_definition :AguaCheckerSourceFn1483=exactBool "match_lit".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_match_lit_lookup :lookup AguaCheckerSourceProgram "match_lit"=Some(exactMatch boolLiteralBytes).
Proof. rewrite <-checker_match_lit_definition;vm_compute;reflexivity. Qed.
Theorem checker_match_word_lookup :lookup AguaCheckerSourceProgram "match_word"=Some(exactMatch wordLiteralBytes).
Proof. rewrite <-checker_match_word_definition;vm_compute;reflexivity. Qed.
Theorem checker_scan_bool_lookup :lookup AguaCheckerSourceProgram "scan_bool"=Some(exactBool "match_lit").
Proof. rewrite <-checker_scan_bool_definition;vm_compute;reflexivity. Qed.
Theorem checker_scan_binder_lookup :lookup AguaCheckerSourceProgram "scan_binder_info"=Some(exactBinder "match_word").
Proof. rewrite <-checker_scan_binder_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_scan_bool_source fuel s index values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_bool"[index]s=Ok(values,final) ->
 values=boolSourceWords(frontInput(heap s))(Z.to_nat(U index)) /\ final=s.
Proof.
 apply(bool_source_invoke AguaCheckerSourceProgram fuel "scan_bool" "match_lit");
 [exact checker_scan_bool_lookup|exact checker_match_lit_lookup].
Qed.
Theorem checker_scan_binder_source fuel s index values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_binder_info"[index]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorBinderInfo.scanBinderInfo(frontInput(heap s))(Z.to_nat(U index))))] /\ final=s.
Proof.
 apply(binder_source_invoke AguaCheckerSourceProgram fuel "scan_binder_info" "match_word");
 [exact checker_scan_binder_lookup|exact checker_match_word_lookup].
Qed.
Print Assumptions checker_scan_bool_source.
Print Assumptions checker_scan_binder_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiterals.v').write_text(TEXT)
 print('Generated four exact literal/bool/binder function comparisons and full source-result contracts.')
if __name__=='__main__':main()
