#!/usr/bin/env python3
"""Bind the exact original hint reader and declaration member metadata to source hints."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSourceSubEnd
 AguaLFrontHintPayloadCode AguaLFrontHintPayloadExecution AguaLFrontHintPayloadSource AguaLFrontHintSourceShape
 AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural ScanCursorResult ScanCursorHints
 AguaCheckerSourceProgram AguaCheckerFrontKeyEnd AguaCheckerFrontValueAt AguaCheckerFrontObjectPrefix AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode
 AguaCheckerFrontDeclPayload AguaCheckerFrontDeclSourceFields @PART@.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSourceSubEnd
 AguaLFrontHintPayloadCode AguaLFrontHintPayloadExecution AguaLFrontHintPayloadSource AguaLFrontHintSourceShape
 AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hint_payload_definition:AguaCheckerSourceFn@INDEX@=exactHintPayload.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hint_payload_lookup:lookup AguaCheckerSourceProgram "hints_val"=Some exactHintPayload.
Proof. rewrite <-checker_hint_payload_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_hint_payload_result fuel s index values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hints_val"[index]s=Ok(values,final)->
 values=hintPayloadValue(heap s)index/\final=s.
Proof.
 destruct fuel as[|fuel].
 - unfold invoke at 1;rewrite checker_hint_payload_lookup;cbn[exec bind];discriminate.
 - apply hint_payload_invoke;[exact checker_hint_payload_lookup|exact checker_skip_ws_lookup|
   exact checker_key_end_lookup|exact checker_value_at_lookup|exact checker_num_end_lookup|
   exact checker_skip_digits_lookup|exact checker_read_nat_lookup].
Qed.
Theorem checker_hint_payload_source fuel s index hints ending values final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ScanCursorHints.scanHints(frontInput(heap s))index=Success hints ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hints_val"[W(Z.of_nat index)]s=Ok(values,final)->
 final=s/\HintPayload values hints.
Proof.
 intros Size Source Run;destruct(checker_hint_payload_result fuel s(W(Z.of_nat index))values final Run)as[Values Final].
 split;[exact Final|rewrite Values;eapply hint_payload_source;eassumption].
Qed.
Theorem checker_d_member_hints_source fuel s position index hints ending n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ScanCursorHints.scanHints(frontInput(heap s))index=Success hints ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 15;W(Z.of_nat index);n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=W(Z.of_nat ending)/\HintPayload[nth 5 returned(W 0);nth 6 returned(W 0)]hints.
Proof.
 intros Size Source Run.
 pose proof(hints_source_inside _ _ _ _ Source)as Inside.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 unfold invoke at 1 in Run;rewrite checker_d_member_lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 repeat progress(normalize_constants Run).
 match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"scan_hints" ?args ?ready]=>
  destruct(invoke program(exec program remaining)"scan_hints"args ready)as[[scanned after]|error]eqn:Scan;cbn[bind]in Run;[|discriminate];
  destruct(checker_hints_source_success remaining ready(W(Z.of_nat index))scanned after ltac:(cbn[heap setLoc];lia)Scan)
  as[Scanned After];subst after;
  cbn[heap setLoc]in Scanned;rewrite word_constant_value in Scanned by lia;rewrite Nat2Z.id,Source in Scanned;
  cbn[readerEnd]in Scanned;subst scanned
 end.
 repeat progress(normalize_constants Run).
 match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"hints_val" ?args ?ready]=>
  destruct(invoke program(exec program remaining)"hints_val"args ready)as[[metadata after]|error]eqn:Metadata;
  cbn[bind]in Run;[|discriminate];
  destruct(checker_hint_payload_source remaining ready index hints ending metadata after
   ltac:(cbn[heap setLoc];exact Size)ltac:(cbn[heap setLoc];exact Source)Metadata)as[After Meaning];subst after
 end.
 repeat progress(normalize_constants Run).
 destruct s;injection Run as Returned Final;subst returned final;split;[reflexivity|split;[reflexivity|]].
 apply hint_payload_slots;exact Meaning.
Qed.
Print Assumptions checker_hint_payload_source.
Print Assumptions checker_d_member_hints_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hints_val')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontHintPayload.v').write_text(text)
 print('Generated actual hint payload and declaration-member source interpretation.')
if __name__=='__main__':main()
