#!/usr/bin/env python3
"""Compose remaining actual declaration/list validators with direct source parsers."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

HEADER = r'''(** Actual pinned nested/text declaration invocation source endpoints.
    Every nested call, reader result and finite loop is constructed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontDeclEndpoints
 AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation AguaLFrontDeclResult AguaLFrontDeclUniform AguaLFrontPrimitiveObjectList
 AguaLFrontSourcePrimitiveLists AguaLFrontSourceRecursor AguaLFrontSourceRecursorList AguaLFrontSourceInductiveDecl
 AguaLFrontSourceTextDecl AguaLFrontSourceSubEnd ScanCursorRuleList ScanCursorIndCtorList ScanCursorIndTypeList
 ScanCursorIndRecList ScanCursorIndRec ScanCursorIndDecl ScanCursorDefDecl ScanCursorQuotDecl
 AguaCheckerFrontDeclNested AguaCheckerFrontDeclEndpoints AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontDeclEndpoints
 AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation AguaLFrontDeclResult AguaLFrontDeclUniform AguaLFrontPrimitiveObjectList
 AguaLFrontSourcePrimitiveLists AguaLFrontSourceRecursor AguaLFrontSourceRecursorList AguaLFrontSourceInductiveDecl
 AguaLFrontSourceTextDecl AguaLFrontSourceSubEnd.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke declUniformFuel declPrimitiveBudget primitiveObjectListBudget declWordValue.
'''
SCHEMAS=[
 ('rules','scan_rules','primitiveObjectListBudget','checker_rules_uniform','ruleListValue','rule_list_source','ScanCursorRuleList.scanRules'),
 ('ctors','scan_ind_ctors','primitiveObjectListBudget','checker_ind_ctors_uniform','ctorListValue','ctor_list_source','ScanCursorIndCtorList.scanIndCtors'),
 ('types','scan_ind_types','primitiveObjectListBudget','checker_ind_types_uniform','typeListValue','type_list_source','ScanCursorIndTypeList.scanIndTypes'),
 ('rec','scan_ind_rec','checkerRecBudget','checker_ind_rec_uniform','recValue','rec_source_value','ScanCursorIndRec.scanIndRec'),
 ('recs','scan_ind_recs','checkerRecListBudget','checker_ind_recs_uniform','recListValue','rec_list_source','ScanCursorIndRecList.scanIndRecs'),
 ('ind','scan_ind_decl','checkerIndBudget','checker_ind_decl_uniform','indValue','ind_source_value','ScanCursorIndDecl.scanIndDecl')]

def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 text=HEADER
 for label,name,budget,invoke,value,source,scan in SCHEMAS:
  text+=f'''Theorem checker_{label}_source_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->({budget}(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[index]s=
 Ok([W(Z.of_nat(readerEnd({scan}(frontInput(heap s))(Z.to_nat(U index)))))],s).
Proof.
 intros Size Enough;rewrite {invoke} by assumption.
 change(Ok([{value}(heap s)index],s)=Ok([W(Z.of_nat(readerEnd({scan}(frontInput(heap s))(Z.to_nat(U index)))))],s)).
 rewrite {source} by exact Size;reflexivity.
Qed.
Print Assumptions checker_{label}_source_uniform.
'''
 for label,fields,mask,scan in [('def','defFields',124,'ScanCursorDefDecl.scanDefDecl'),('quot','quotFields',15,'ScanCursorQuotDecl.scanQuotDecl')]:
  text+=f'''Theorem checker_{label}_source_complete s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram
 (declInvokeFuel(heap s)index(Nat.max(declPrimitiveBudget(heap s))(checkerDeclEndpointBudget(heap s)))))
 "scan_{label}"[index]s=Ok([W(Z.of_nat(readerEnd({scan}(frontInput(heap s))(Z.to_nat(U index)))))],s).
Proof.
 intro Size;rewrite checker_decl_{label}_complete by exact Size.
 rewrite(decl_value_single(endpointDeclRead checkerDeclEndpoint){fields} {mask}(heap s)index).
 change(Ok([{label}Value(heap s)index],s)=Ok([W(Z.of_nat(readerEnd({scan}(frontInput(heap s))(Z.to_nat(U index)))))],s)).
 rewrite {label}_source_value by lia;reflexivity.
Qed.
Print Assumptions checker_{label}_source_complete.
'''
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontDeclNestedSource.v').write_text(text)
 print('Generated eight nested/text/list actual invocation-source endpoint theorems.')
if __name__=='__main__':main()
