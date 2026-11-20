#!/usr/bin/env python3
"""Construct every actual line_rec callee and the complete pinned invocation."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA

DECL=r'''(** Uniform actual declaration children reached by line_rec. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas
 AguaLFrontDeclUniform AguaLFrontDeclEndpoints AguaLFrontDeclEndpointSchemas
 AguaLFrontLineRecDeclaration AguaCheckerFrontDeclPrimitive AguaCheckerFrontDeclEndpoints
 AguaCheckerFrontDeclNested AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas
 AguaLFrontDeclUniform AguaLFrontDeclEndpoints AguaLFrontDeclEndpointSchemas AguaLFrontLineRecDeclaration.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerLineDeclValue name:=if String.eqb name "scan_axiom"then declWordValue primitiveDeclRead axiomFields 15 else
 if String.eqb name "scan_def"then declWordValue(endpointDeclRead checkerDeclEndpoint)defFields 124 else
 if String.eqb name "scan_thm"then declWordValue primitiveDeclRead thmFields 30 else
 if String.eqb name "scan_opaque"then declWordValue primitiveDeclRead opaqueFields 62 else
 if String.eqb name "scan_quot"then declWordValue(endpointDeclRead checkerDeclEndpoint)quotFields 15 else checkerIndValue.
Definition checkerLineTextBudget m:=declUniformFuel(Nat.max(declPrimitiveBudget m)(checkerDeclEndpointBudget m)).
Definition checkerLineDeclBudget m:=Nat.max(declUniformFuel(declPrimitiveBudget m))
 (Nat.max(checkerLineTextBudget m)(checkerIndBudget m)).
Local Opaque AguaCheckerSourceProgram exec invoke declUniformFuel declWordValue declPrimitiveBudget checkerLineTextBudget checkerIndBudget.
'''
for label,fields,mask,primitive in [('axiom','axiomFields',15,'axiom_primitive'),('thm','thmFields',30,'theorem_primitive'),('opaque','opaqueFields',62,'opaque_primitive')]:
 DECL+=f'''Theorem checker_line_{label}_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 (declUniformFuel(declPrimitiveBudget(heap s))<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_{label}"[index]s=
 Ok([declWordValue primitiveDeclRead {fields} {mask}(heap s)index],s).
Proof.
 intros Size Enough;exact(decl_uniform AguaCheckerSourceProgram "scan_{label}" "next_member" {fields} {mask}
 primitiveDeclRead(declPrimitiveBudget(heap s))fuel s index checker_decl_{label}_lookup
 (primitive_decl_calls AguaCheckerSourceProgram {fields}(heap s)checker_primitive_decl_program {primitive} Size)
 Size(primitive_slot_progress {fields}(heap s))Enough).
Qed.
'''
for label,fields,mask,schema in [('def','defFields',124,'definition_endpoints'),('quot','quotFields',15,'quotient_endpoints')]:
 DECL+=f'''Theorem checker_line_{label}_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->(checkerLineTextBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_{label}"[index]s=
 Ok([declWordValue(endpointDeclRead checkerDeclEndpoint){fields} {mask}(heap s)index],s).
Proof.
 intros Size Enough;exact(decl_uniform AguaCheckerSourceProgram "scan_{label}" "next_member" {fields} {mask}
 (endpointDeclRead checkerDeclEndpoint)(Nat.max(declPrimitiveBudget(heap s))(checkerDeclEndpointBudget(heap s)))fuel s index
 checker_decl_{label}_lookup
 (endpoint_decl_calls AguaCheckerSourceProgram checkerDeclEndpoint textHintNames {fields}(heap s)(checkerDeclEndpointBudget(heap s))
 checker_primitive_decl_program {schema}(checker_decl_endpoint_calls(heap s)Size)ltac:(lia))
 ltac:(lia)(endpoint_slot_progress checkerDeclEndpoint {fields}(heap s))Enough).
Qed.
'''
DECL+=r'''Theorem checker_line_decl_calls m fuel:
 Z.of_nat(List.length(bytes m 243))+4<wordModulus->(checkerLineDeclBudget m<=fuel)%nat->
 LineDeclCalls AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerLineDeclValue m.
Proof.
 intros Size Enough name s start Named Heap;unfold lineDeclNames in Named;
 destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
 unfold checkerLineDeclValue;cbn[String.eqb];rewrite <-Heap;
 first[apply checker_line_axiom_uniform|apply checker_line_def_uniform|apply checker_line_thm_uniform|
 apply checker_line_opaque_uniform|apply checker_line_quot_uniform|apply checker_ind_decl_uniform];
 rewrite Heap;unfold checkerLineDeclBudget in Enough;lia.
Qed.
Print Assumptions checker_line_decl_calls.
'''
CALLS=r'''(** Every line_rec child contract follows from a proved invocation of
    the pinned emitted function. No helper result or successful call is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecNumericCalls AguaLFrontLineRecStructured
 AguaLFrontLineRecLiteral AguaLFrontLineRecMeta AguaLFrontLineRecDispatch AguaLFrontLineRecLoop
 AguaLFrontQuotedNatCode AguaLFrontNatListTotal AguaLFrontNatListInvocationComplete
 AguaLFrontRecNatInvocation AguaLFrontBracedInvocation AguaLFrontSourceRecordEntry AguaLFrontSourceScanStringReadout
 AguaCheckerFrontLineRecDeclarations AguaCheckerFrontQuotedNat AguaCheckerFrontRecNat AguaCheckerFrontBraced
 AguaCheckerFrontRecordCompletion AguaCheckerFrontValueCompletion AguaCheckerFrontMemberCompletion
 AguaCheckerFrontSlotNat AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode AguaCheckerFrontSubValues
 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontLineRecNumericCalls AguaLFrontLineRecStructured
 AguaLFrontLineRecLiteral AguaLFrontLineRecMeta AguaLFrontLineRecDispatch AguaLFrontLineRecLoop
 AguaLFrontQuotedNatCode AguaLFrontNatListTotal AguaLFrontNatListInvocationComplete
 AguaLFrontRecNatInvocation AguaLFrontBracedInvocation AguaLFrontSourceRecordEntry AguaLFrontSourceScanStringReadout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerLineReaders:LineRecReaders:={|
 lineListReader:=natListValue;linePairReader:=recNatValue;lineRecordReader:=recordValue;
 lineQuotedReader:=quotedNatValue;lineStringReader:=sourceScanString;
 lineDeclReader:=checkerLineDeclValue;lineMetaReader:=bracedValue|}.
Definition checkerLineReaderBudget m:=Nat.max(24+3*List.length(bytes m 243))(checkerLineDeclBudget m).
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineDeclBudget quotedNatValue sourceScanString natListValue recNatValue recordValue bracedValue.
Theorem checker_line_reader_calls m fuel:
 Z.of_nat(List.length(bytes m 243))+4<wordModulus->(checkerLineReaderBudget m<=fuel)%nat->
 LineRecCalls AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerLineReaders m.
Proof.
 intros Size Enough;assert(Base:(24+3*List.length(bytes m 243)<=fuel)%nat)by(unfold checkerLineReaderBudget in Enough;lia).
 constructor;cbn[checkerLineReaders lineListReader linePairReader lineRecordReader lineQuotedReader lineStringReader lineDeclReader lineMetaReader].
 - apply line_numeric_calls;[exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|
   exact checker_read_nat_lookup|unfold lineNumericBudget;lia].
 - constructor.
   + intros s start Heap;rewrite <-Heap;apply(nat_list_complete AguaCheckerSourceProgram fuel "scan_nat_list" "num_end" "skip_digits");
     [exact checker_nat_list_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|rewrite Heap;lia|rewrite Heap;lia].
   + intros s start Heap;rewrite <-Heap;apply checker_rec_nat_complete;rewrite Heap;lia.
   + intros s start kind required Heap;rewrite <-Heap;apply checker_sub_record_complete;rewrite Heap;lia.
 - constructor.
   + intros s start Heap;rewrite <-Heap;destruct fuel as[|[|fuel]];try lia;apply checker_quoted_nat_complete.
   + intros s start Heap;rewrite <-Heap;apply checker_scan_string_source_complete;rewrite Heap;lia.
   + intros s start Heap Nonzero;rewrite <-Heap;apply checker_quoted_nat_payload_complete;
     [rewrite Heap;lia|rewrite Heap;apply eqb_false;exact Nonzero|rewrite Heap;lia].
 - apply checker_line_decl_calls;[exact Size|unfold checkerLineReaderBudget in Enough;lia].
 - intros s start Heap;rewrite <-Heap;apply checker_skip_braced_complete;rewrite Heap;lia.
 - intros s index want Heap;rewrite <-Heap;apply checker_next_member_complete;rewrite Heap;lia.
Qed.
Theorem checker_line_budget_calls m:
 Z.of_nat(List.length(bytes m 243))+4<wordModulus->
 LineRecBudgetCalls AguaCheckerSourceProgram checkerLineReaders m(checkerLineReaderBudget m).
Proof. intros Size fuel Enough;apply checker_line_reader_calls;assumption. Qed.
Print Assumptions checker_line_budget_calls.
'''
COMPLETE=r'''(** Full invocation of the exact pinned line_rec artifact: all branches,
    all actual callees, loop progress, computed payload words, restored caller. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontLineRecResult
 AguaCheckerFrontLineRecTemplates AguaCheckerFrontLineRecCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontLineRecResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerLineRecBudget m:=(lineRecCount+checkerLineReaderBudget m)%nat.
Local Opaque AguaCheckerSourceProgram exec invoke lineRecCount lineRecValue checkerLineReaderBudget.
Theorem checker_line_rec_complete fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->(checkerLineRecBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"line_rec"[index]s=
 Ok(lineRecValue checkerLineReaders(heap s)index,s).
Proof.
 intros Size Enough;apply(line_rec_complete AguaCheckerSourceProgram checkerLineReaders(heap s)(checkerLineReaderBudget(heap s)));
 [exact checker_line_rec_lookup|apply checker_line_budget_calls;exact Size|reflexivity|lia|exact Enough].
Qed.
Theorem checker_line_rec_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(checkerLineRecBudget(heap s)))"line_rec"[index]s=
 Ok(lineRecValue checkerLineReaders(heap s)index,s).
Proof. intro Size;apply checker_line_rec_complete;[exact Size|apply Nat.le_refl]. Qed.
Theorem checker_line_rec_result m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 LineRecResult m index(lineRecValue checkerLineReaders m index).
Proof. apply line_value_result. Qed.
Print Assumptions checker_line_rec_result.
Print Assumptions checker_line_rec_complete.
Print Assumptions checker_line_rec_finite.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerFrontLineRecDeclarations',DECL),('AguaCheckerFrontLineRecCalls',CALLS),('AguaCheckerFrontLineRecComplete',COMPLETE)]:
  (a.output/(name+'.v')).write_text(text)
 print('Generated complete actual line_rec invocation and all constructed child calls.')
if __name__=='__main__':main()
