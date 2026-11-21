#!/usr/bin/env python3
"""Bind original declaration string-code and member calls to exact source strings."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontEscapeLoopCode AguaLFrontMatchCode AguaLFrontDeclStringCode AguaLFrontDeclStringExecution
 AguaLFrontDeclStringSource AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontSourceStringBody AguaLFrontSourceScanStringReadout ScanTypes ScanFastString ScanCursorResult
 AguaCheckerSourceData AguaCheckerSourceProgram AguaCheckerFrontStringScan AguaCheckerFrontScanString
 AguaCheckerFrontDeclPayload @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontEscapeLoopCode AguaLFrontMatchCode AguaLFrontDeclStringCode AguaLFrontDeclStringExecution
 AguaLFrontDeclStringSource AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontSourceStringBody AguaLFrontSourceScanStringReadout ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_declaration_literal_bytes:AguaCheckerSourceData0003=declarationLiteralBytes.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_match_dlit_definition:AguaCheckerSourceFn@MATCH@=exactMatch declarationLiteralBytes.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_str_code_definition:AguaCheckerSourceFn@CODE@=exactDeclStringCode.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_match_dlit_lookup:lookup AguaCheckerSourceProgram "match_dlit"=Some(exactMatch declarationLiteralBytes).
Proof. rewrite <-checker_match_dlit_definition;vm_compute;reflexivity. Qed.
Theorem checker_str_code_lookup:lookup AguaCheckerSourceProgram "str_code"=Some exactDeclStringCode.
Proof. rewrite <-checker_str_code_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_str_code_result fuel s index ending key values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_code"[index;ending;key]s=Ok(values,final)->
 values=[declStringCodeValue(heap s)escapeClasses declarationLiteralBytes index ending key]/\final=s.
Proof.
 destruct fuel as[|fuel].
 - unfold invoke at 1;rewrite checker_str_code_lookup;cbn[exec bind];discriminate.
 - apply decl_string_code_invoke;[exact checker_str_code_lookup|exact checker_has_escape_lookup|exact checker_match_dlit_lookup].
Qed.
Theorem checker_d_member_string_source fuel key s position index text ending n ps ty value hint height flags returned final:
 (key=W 54\/key=W 28)->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ScanFastString.scanString(frontInput(heap s))index=Success text ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;key;W(Z.of_nat index);n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat ending);n;ps;ty;value;hint;height;
 declStringCodeValue(heap s)escapeClasses declarationLiteralBytes
  (add(W(Z.of_nat index))(W 1))(sub(W(Z.of_nat ending))(W 1))key].
Proof.
 intros Keys Size Source Run.
 destruct(source_string_body _ _ _ _ Source)as[closing[Ending[Before[Last Body]]]].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 destruct Keys as[->| ->].
 all:unfold invoke at 1 in Run;rewrite checker_d_member_lookup in Run;
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run;
 repeat progress(normalize_constants Run).
 all:match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"scan_string" ?args ?ready]=>
  destruct(invoke program(exec program remaining)"scan_string"args ready)as[[scanned after]|error]eqn:Scan;
  cbn[bind]in Run;[|discriminate];
  destruct(checker_scan_string_source remaining ready(W(Z.of_nat index))scanned after
   ltac:(cbn[heap setLoc];exact Size)Scan)as[Scanned After];subst after;
  cbn[heap setLoc]in Scanned;unfold sourceScanString in Scanned;
  rewrite word_constant_value in Scanned by lia;rewrite Nat2Z.id,Source in Scanned;
  cbn[stringReadout]in Scanned;subst scanned
 end.
 all:repeat progress(normalize_constants Run).
 all:match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"str_code" [?start;?last;?code] ?ready]=>
  destruct(invoke program(exec program remaining)"str_code"[start;last;code]ready)as[[metadata after]|error]eqn:Metadata;
  cbn[bind]in Run;[|discriminate];
  destruct(checker_str_code_result remaining ready start last code metadata after Metadata)as[Values After];
  subst metadata after
 end.
 all:repeat progress(normalize_constants Run).
 all:destruct s;injection Run as Returned Final;subst returned final;split;reflexivity.
Qed.
Theorem checker_d_member_safety_accepted fuel s position index text ending n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ScanFastString.scanString(frontInput(heap s))index=Success text ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 54;W(Z.of_nat index);n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 nth 7 returned(W 0)=W 1->text=ScanTypes.bytes "safe".
Proof.
 intros Size Source Run Flag.
 destruct(checker_d_member_string_source fuel(W 54)s position index text ending n ps ty value hint height flags returned final
  ltac:(auto)Size Source Run)as[_ Values].
 rewrite Values in Flag;cbn[nth]in Flag;eapply decl_string_safe_source;eassumption.
Qed.
Theorem checker_d_member_quotient_accepted fuel s position index text ending n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ScanFastString.scanString(frontInput(heap s))index=Success text ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 28;W(Z.of_nat index);n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 1<=U(nth 7 returned(W 0))<=4->QuotientText(nth 7 returned(W 0))text.
Proof.
 intros Size Source Run Flag.
 destruct(checker_d_member_string_source fuel(W 28)s position index text ending n ps ty value hint height flags returned final
  ltac:(auto)Size Source Run)as[_ Values].
 rewrite Values in Flag|-*;cbn[nth]in *;eapply decl_string_quotient_source;[exact Size|exact Source|reflexivity|exact Flag].
Qed.
Print Assumptions checker_str_code_result.
Print Assumptions checker_d_member_string_source.
Print Assumptions checker_d_member_safety_accepted.
Print Assumptions checker_d_member_quotient_accepted.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source)
 if data[3]!=b'safetypectorliftind':raise ValueError('pinned declaration literal table changed')
 indices={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in ('match_dlit','str_code')}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({v//32 for v in indices.values()}))
 text=TEXT.replace('@PARTS@',parts).replace('@MATCH@',f'{indices["match_dlit"]:04d}').replace('@CODE@',f'{indices["str_code"]:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclString.v').write_text(text)
 print('Generated actual declaration string classifier and accepted source metadata bridge.')
if __name__=='__main__':main()
