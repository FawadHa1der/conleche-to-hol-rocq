#!/usr/bin/env python3
"""Match actual declaration field endpoints and scalar payloads to source readers."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLReadOnlyCalls AguaLInvokeResults AguaLFrontInputList
 AguaLFrontDeclMemberBool AguaLFrontDeclMemberTextCalls AguaLFrontDeclNaturalSource AguaLFrontDeclMemberNatural
 AguaLFrontDeclMemberListSource AguaLFrontDeclMemberAll AguaLFrontDeclMemberCoreFrame AguaLFrontSourceConstantPayload
 AguaLFrontSourcePayloadNatural AguaLFrontSourceScanStringReadout AguaLFrontSourceSubEnd ScanCursorResult ScanCursorObjectReaders ScanCursorHints ScanCursorNatList
 AguaCheckerSourceProgram AguaCheckerFrontDeclPayload AguaCheckerFrontSubValues AguaCheckerFrontHints AguaCheckerFrontScanString AguaCheckerFrontDecimalLeaves AguaCheckerFrontLiterals.
Import ListNotations X64Words AguaL AguaLReadOnlyCalls AguaLInvokeResults AguaLFrontInputList
 AguaLFrontDeclMemberBool AguaLFrontDeclMemberTextCalls AguaLFrontDeclNaturalSource AguaLFrontDeclMemberNatural
 AguaLFrontDeclMemberListSource AguaLFrontDeclMemberAll AguaLFrontDeclMemberCoreFrame AguaLFrontSourceConstantPayload
 AguaLFrontSourcePayloadNatural AguaLFrontSourceScanStringReadout AguaLFrontSourceSubEnd ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hints_source_success fuel s start scanned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_hints"[start]s=Ok(scanned,final)->
 scanned=[W(Z.of_nat(readerEnd(ScanCursorHints.scanHints(frontInput(heap s))(Z.to_nat(U start)))))]/\final=s.
Proof.
 intros Size Run;exact(invoke_success_unique AguaCheckerSourceProgram fuel 9 "scan_hints"[start]s scanned final _ s Run
 (checker_hints_source_finite s start Size)).
Qed.
Definition checkerDeclTextEnd field m start:=match field with
 |TextHint=>W(Z.of_nat(readerEnd(ScanCursorHints.scanHints(frontInput m)(Z.to_nat(U start)))))
 |_=>sourceScanString m start end.
Theorem checker_d_member_text_endpoint fuel field s position start n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;declTextKey field;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=checkerDeclTextEnd field(heap s)start.
Proof.
 intros Size Run.
 assert(Closed:ReadOnlyClosed checkerDeclarationReaderCalls AguaCheckerSourceProgram)
 by(apply read_only_program_closed;exact checker_declaration_readers_safe).
 assert(ScanAllowed:checkerDeclarationReaderCalls(declTextScanner field)=true)by(destruct field;vm_compute;reflexivity).
 assert(ValueAllowed:checkerDeclarationReaderCalls(declTextValue field)=true)by(destruct field;vm_compute;reflexivity).
 destruct(decl_member_text_calls checkerDeclarationReaderCalls AguaCheckerSourceProgram fuel "d_member"field s
 position start n ps ty value hint height flags returned final Closed ScanAllowed ValueAllowed checker_d_member_lookup Run)
 as[Final[scanned[Scan Header]]].
 split;[exact Final|rewrite Header].
 destruct field;cbn[declTextScanner]in Scan;cbn[checkerDeclTextEnd].
 - destruct(checker_hints_source_success fuel s start scanned s ltac:(lia)Scan)as[Values _];rewrite Values;reflexivity.
 - destruct(checker_scan_string_source fuel s start scanned s Size Scan)as[Values _];rewrite Values;reflexivity.
 - destruct(checker_scan_string_source fuel s start scanned s Size Scan)as[Values _];rewrite Values;reflexivity.
Qed.
Theorem checker_d_member_bool_source fuel s position start n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 26;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=declBoolResult(heap s)start n ps ty value hint height.
Proof. apply decl_member_bool;[exact checker_d_member_lookup|exact checker_scan_bool_lookup|exact checker_match_lit_lookup]. Qed.
Theorem checker_d_member_parameters_source fuel s position start n ps ty value hint height flags returned final ids ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 31;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat ending);n;start;ty;value;hint;height;flags]/\ListPointer(heap final)start ids.
Proof.
 apply decl_member_parameter_source;[exact checker_d_member_lookup|exact checker_nat_list_lookup|
 exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_d_member_all_source fuel s position start n ps ty value hint height flags returned final ids ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 1;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat ending);n;ps;ty;value;hint;height;flags].
Proof.
 apply decl_member_all_source;[exact checker_d_member_lookup|exact checker_nat_list_lookup|
 exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_d_member_core_frame fuel s position key start n ps ty value hint height flags returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 (nth 1 returned(W 0)=n\/key=W 34)/\(nth 3 returned(W 0)=ty\/key=W 61)/\(nth 4 returned(W 0)=value\/key=W 65).
Proof. apply decl_member_core_frame;exact checker_d_member_lookup. Qed.
Inductive checkerDeclNaturalField:=DeclNameField|DeclTypeField|DeclValueField.
Definition checkerDeclNaturalKey field:=match field with DeclNameField=>W 34|DeclTypeField=>W 61|DeclValueField=>W 65 end.
Definition checkerDeclNaturalSlot field:=match field with DeclNameField=>1%nat|DeclTypeField=>3%nat|DeclValueField=>4%nat end.
Theorem checker_d_member_natural_source fuel field s position index source ending n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success source ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [W(Z.of_nat position);checkerDeclNaturalKey field;W(Z.of_nat index);n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=W(Z.of_nat ending)/\NaturalValue(nth(checkerDeclNaturalSlot field)returned(W 0))source.
Proof.
 intros Size Bounds Reader Run.
 assert(Keys:checkerDeclNaturalKey field=W 34\/checkerDeclNaturalKey field=W 61\/checkerDeclNaturalKey field=W 65)
 by(destruct field;simpl;auto).
 destruct(checker_d_member_natural fuel s(W(Z.of_nat position))(checkerDeclNaturalKey field)(W(Z.of_nat index))
 n ps ty value hint height flags returned final Keys Run)as[Final Returned].
 subst returned;split;[exact Final|].
 pose proof(declaration_natural_endpoint(heap s)position index source ending Size Bounds Reader)as End.
 pose proof(declaration_natural_payload(heap s)position index source ending Size Bounds Reader)as Payload.
 destruct field;cbn[checkerDeclNaturalKey checkerDeclNaturalSlot declNaturalResult];
 change(eqb(W 34)(W 34))with true||idtac;
 change(eqb(W 61)(W 34))with false||idtac;
 change(eqb(W 61)(W 61))with true||idtac;
 change(eqb(W 65)(W 34))with false||idtac;
 change(eqb(W 65)(W 61))with false||idtac;
 cbn[hd nth];split;assumption.
Qed.
Print Assumptions checker_d_member_text_endpoint.
Print Assumptions checker_d_member_bool_source.
Print Assumptions checker_d_member_natural_source.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclSourceFields.v').write_text(TEXT)
    print('Generated actual declaration numeric/Boolean/text source field correspondence.')
if __name__=='__main__':main()
