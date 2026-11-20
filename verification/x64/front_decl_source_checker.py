#!/usr/bin/env python3
"""Compose six actual pinned validator invocations with exact source parsers."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

HEADER = r'''(** Exact pinned artifact invocations return direct-source declaration
    parser endpoints and restore the complete caller state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas AguaLFrontDeclUniform
 AguaLFrontSourceDeclPrimitiveValues AguaLFrontSourceSubEnd
 ScanCursorAxiomDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorIndCtor ScanCursorIndType ScanCursorRule
 AguaCheckerFrontDeclPrimitive AguaCheckerFrontObjectListTemplates AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas AguaLFrontDeclUniform
 AguaLFrontSourceDeclPrimitiveValues AguaLFrontSourceSubEnd.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke declUniformFuel declPrimitiveBudget declWordValue primitiveDeclRead.
'''
SCHEMAS = [
 ('axiom','axiom','axiomFields',15,'axiom_primitive','checker_decl_axiom_lookup','ScanCursorAxiomDecl.scanAxiomDecl'),
 ('thm','thm','thmFields',30,'theorem_primitive','checker_decl_thm_lookup','ScanCursorThmDecl.scanThmDecl'),
 ('opaque','opaque','opaqueFields',62,'opaque_primitive','checker_decl_opaque_lookup','ScanCursorOpaqueDecl.scanOpaqueDecl'),
 ('ctor','ind_ctor','indCtorFields',252,'constructor_primitive','checker_decl_indCtor_lookup','ScanCursorIndCtor.scanIndCtor'),
 ('type','ind_type','indTypeFields',2046,'former_primitive','checker_decl_indType_lookup','ScanCursorIndType.scanIndType'),
 ('rule','rule','ruleFields',7,'rule_primitive','checker_rule_lookup','ScanCursorRule.scanRule')]

def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
  raise ValueError('pinned staged source changed')
 text=HEADER
 for label,name,fields,mask,primitive,lookup,source in SCHEMAS:
  text+=f'''Theorem checker_{label}_source_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 (declUniformFuel(declPrimitiveBudget(heap s))<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_{name}"[index]s=
 Ok([W(Z.of_nat(readerEnd({source}(frontInput(heap s))(Z.to_nat(U index)))))],s).
Proof.
 intros Size Enough;rewrite <-({label}_source_value(heap s)index Size).
 exact(decl_uniform AguaCheckerSourceProgram "scan_{name}" "next_member" {fields} {mask} primitiveDeclRead
  (declPrimitiveBudget(heap s))fuel s index {lookup}
  (primitive_decl_calls AguaCheckerSourceProgram {fields}(heap s)checker_primitive_decl_program {primitive} Size)
  Size(primitive_slot_progress {fields}(heap s))Enough).
Qed.
Print Assumptions checker_{label}_source_uniform.
'''
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontDeclSource.v').write_text(text)
 print('Generated six actual invocation/source-parser endpoint theorems.')
if __name__=='__main__':main()
