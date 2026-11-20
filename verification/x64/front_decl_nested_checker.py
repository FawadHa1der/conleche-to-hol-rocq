#!/usr/bin/env python3
"""Construct all nested rule, mutual recursor and inductive-block validators."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Full actual nested declaration-validation execution. Every child
    invocation and loop is constructed; no successful-call premise remains. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas
 AguaLFrontDeclEndpoints AguaLFrontDeclNestedSchemas AguaLFrontDeclUniform AguaLFrontObjectListCode
 AguaLFrontObjectListLoop AguaLFrontObjectListInvocation AguaLFrontPrimitiveObjectList
 AguaCheckerFrontDeclTemplates AguaCheckerFrontDeclPrimitive AguaCheckerFrontObjectListTemplates AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas
 AguaLFrontDeclEndpoints AguaLFrontDeclNestedSchemas AguaLFrontDeclUniform AguaLFrontObjectListCode
 AguaLFrontObjectListLoop AguaLFrontObjectListInvocation AguaLFrontPrimitiveObjectList.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_indRec_lookup:lookup AguaCheckerSourceProgram "scan_ind_rec"=Some(exactDecl "next_member" indRecFields 2046).
Proof. rewrite <-checker_indRec_template;vm_compute;reflexivity. Qed.
Theorem checker_decl_indDecl_lookup:lookup AguaCheckerSourceProgram "scan_ind_decl"=Some(exactDecl "next_member" indDeclFields 26).
Proof. rewrite <-checker_indDecl_template;vm_compute;reflexivity. Qed.
Definition checkerRuleListValue:=objectListValue(declWordValue primitiveDeclRead ruleFields 7).
Definition checkerCtorListValue:=objectListValue(declWordValue primitiveDeclRead indCtorFields 252).
Definition checkerTypeListValue:=objectListValue(declWordValue primitiveDeclRead indTypeFields 2046).
Definition checkerRecEndpoint(name:string):=checkerRuleListValue.
Definition checkerRecChildBudget m:=Nat.max(declPrimitiveBudget m)(primitiveObjectListBudget m).
Definition checkerRecBudget m:=declUniformFuel(checkerRecChildBudget m).
Definition checkerRecValue:=declWordValue(endpointDeclRead checkerRecEndpoint)indRecFields 2046.
Definition checkerRecListValue:=objectListValue checkerRecValue.
Definition checkerRecListBudget m:=declUniformFuel(checkerRecBudget m).
Definition checkerIndEndpoint name m index:=if String.eqb name "scan_ind_ctors"then checkerCtorListValue m index else
 if String.eqb name "scan_ind_recs"then checkerRecListValue m index else checkerTypeListValue m index.
Definition checkerIndChildBudget m:=Nat.max(primitiveObjectListBudget m)(checkerRecListBudget m).
Definition checkerIndBudget m:=declUniformFuel(Nat.max(declPrimitiveBudget m)(checkerIndChildBudget m)).
Definition checkerIndValue:=declWordValue(endpointDeclRead checkerIndEndpoint)indDeclFields 26.
Local Opaque AguaCheckerSourceProgram exec invoke declUniformFuel declPrimitiveBudget primitiveObjectListBudget declWordValue objectListValue.
Theorem checker_rules_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(primitiveObjectListBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_rules"[index]s=Ok([checkerRuleListValue(heap s)index],s).
Proof.
 exact(primitive_object_list_uniform AguaCheckerSourceProgram "scan_rules" "scan_rule" ruleFields 7 fuel s index
 checker_primitive_decl_program rule_primitive checker_rules_lookup checker_rule_lookup).
Qed.
Theorem checker_ind_ctors_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(primitiveObjectListBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_ctors"[index]s=Ok([checkerCtorListValue(heap s)index],s).
Proof.
 exact(primitive_object_list_uniform AguaCheckerSourceProgram "scan_ind_ctors" "scan_ind_ctor" indCtorFields 252 fuel s index
 checker_primitive_decl_program constructor_primitive checker_ind_ctors_lookup checker_decl_indCtor_lookup).
Qed.
Theorem checker_ind_types_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(primitiveObjectListBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_types"[index]s=Ok([checkerTypeListValue(heap s)index],s).
Proof.
 exact(primitive_object_list_uniform AguaCheckerSourceProgram "scan_ind_types" "scan_ind_type" indTypeFields 2046 fuel s index
 checker_primitive_decl_program former_primitive checker_ind_types_lookup checker_decl_indType_lookup).
Qed.
Theorem checker_rec_endpoint_calls m:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 EndpointCalls AguaCheckerSourceProgram checkerRecEndpoint ruleListNames m(primitiveObjectListBudget m).
Proof.
 intros Size name fuel s index Named Enough Heap;destruct Named as[<-|[]].
 change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_rules"[index]s=Ok([checkerRuleListValue m index],s)).
 rewrite <-Heap;apply checker_rules_uniform;rewrite Heap;assumption.
Qed.
Theorem checker_ind_rec_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(checkerRecBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_rec"[index]s=Ok([checkerRecValue(heap s)index],s).
Proof.
 intros Size Enough;exact(decl_uniform AguaCheckerSourceProgram "scan_ind_rec" "next_member" indRecFields 2046
 (endpointDeclRead checkerRecEndpoint)(checkerRecChildBudget(heap s))fuel s index checker_decl_indRec_lookup
 (endpoint_decl_calls AguaCheckerSourceProgram checkerRecEndpoint ruleListNames indRecFields(heap s)(primitiveObjectListBudget(heap s))
 checker_primitive_decl_program recursor_endpoints(checker_rec_endpoint_calls(heap s)Size)Size)
 Size(endpoint_slot_progress checkerRecEndpoint indRecFields(heap s))Enough).
Qed.
Theorem checker_ind_recs_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(checkerRecListBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_recs"[index]s=Ok([checkerRecListValue(heap s)index],s).
Proof.
 intros Size Enough;apply(object_list_uniform AguaCheckerSourceProgram "scan_ind_recs" "scan_ind_rec"
 checkerRecValue(checkerRecBudget(heap s)));[exact checker_ind_recs_lookup| |exact Enough].
 intros inner t start Budget Heap;rewrite <-Heap;apply checker_ind_rec_uniform;rewrite Heap;assumption.
Qed.
Theorem checker_ind_endpoint_calls m:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 EndpointCalls AguaCheckerSourceProgram checkerIndEndpoint inductiveListNames m(checkerIndChildBudget m).
Proof.
 intros Size name fuel s index Named Enough Heap;cbn[inductiveListNames In]in Named;
 destruct Named as[<-|[<-|[<-|[]]]];unfold checkerIndEndpoint;cbn[String.eqb].
 - rewrite <-Heap;apply checker_ind_ctors_uniform;rewrite Heap;[exact Size|unfold checkerIndChildBudget in Enough;lia].
 - rewrite <-Heap;apply checker_ind_recs_uniform;rewrite Heap;[exact Size|unfold checkerIndChildBudget in Enough;lia].
 - rewrite <-Heap;apply checker_ind_types_uniform;rewrite Heap;[exact Size|unfold checkerIndChildBudget in Enough;lia].
Qed.
Theorem checker_ind_decl_uniform fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(checkerIndBudget(heap s)<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_decl"[index]s=Ok([checkerIndValue(heap s)index],s).
Proof.
 intros Size Enough;exact(decl_uniform AguaCheckerSourceProgram "scan_ind_decl" "next_member" indDeclFields 26
 (endpointDeclRead checkerIndEndpoint)(Nat.max(declPrimitiveBudget(heap s))(checkerIndChildBudget(heap s)))fuel s index checker_decl_indDecl_lookup
 (endpoint_decl_calls AguaCheckerSourceProgram checkerIndEndpoint inductiveListNames indDeclFields(heap s)(checkerIndChildBudget(heap s))
 checker_primitive_decl_program inductive_endpoints(checker_ind_endpoint_calls(heap s)Size)Size)
 Size(endpoint_slot_progress checkerIndEndpoint indDeclFields(heap s))Enough).
Qed.
Theorem checker_ind_decl_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(checkerIndBudget(heap s)))"scan_ind_decl"[index]s=
 Ok([checkerIndValue(heap s)index],s).
Proof. intro Size;apply checker_ind_decl_uniform;[exact Size|apply Nat.le_refl]. Qed.
Print Assumptions checker_rules_uniform.
Print Assumptions checker_ind_ctors_uniform.
Print Assumptions checker_ind_types_uniform.
Print Assumptions checker_ind_rec_uniform.
Print Assumptions checker_ind_recs_uniform.
Print Assumptions checker_ind_decl_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDeclNested.v').write_text(TEXT)
    print('Generated complete actual rule, recursor and inductive-block validators.')


if __name__ == '__main__':
    main()
