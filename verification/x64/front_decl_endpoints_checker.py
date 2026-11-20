#!/usr/bin/env python3
"""Construct the exact definition and quotient-validator invocations."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The pinned definition and quotient validators execute every actual
    string/hint reader and return the computed endpoint with restored caller. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFuel AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclEndpoints AguaLFrontDeclEndpointSchemas AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation
 AguaLFrontHintsCode AguaLFrontSourceScanStringReadout AguaCheckerFrontDeclTemplates AguaCheckerFrontDeclPrimitive
 AguaCheckerFrontHints AguaCheckerFrontValueCompletion AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFuel AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclEndpoints AguaLFrontDeclEndpointSchemas AguaLFrontDeclPrimitiveCalls AguaLFrontDeclInvocation
 AguaLFrontHintsCode AguaLFrontSourceScanStringReadout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerDeclEndpoint name m index:=if String.eqb name "scan_string"then sourceScanString m index else hintsValue m index.
Definition checkerDeclEndpointBudget m:=(9+2*List.length(bytes m 243))%nat.
Theorem checker_decl_def_lookup:lookup AguaCheckerSourceProgram "scan_def"=Some(exactDecl "next_member" defFields 124).
Proof. rewrite <-checker_def_template;vm_compute;reflexivity. Qed.
Theorem checker_decl_quot_lookup:lookup AguaCheckerSourceProgram "scan_quot"=Some(exactDecl "next_member" quotFields 15).
Proof. rewrite <-checker_quot_template;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram sourceScanString hintsValue.
Theorem checker_decl_endpoint_calls m:
 Z.of_nat(List.length(bytes m 243))+4<wordModulus->
 EndpointCalls AguaCheckerSourceProgram checkerDeclEndpoint textHintNames m(checkerDeclEndpointBudget m).
Proof.
 intros Size name fuel s index Named Enough Heap;cbn[textHintNames In]in Named;destruct Named as[<-|[<-|[]]].
 - change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_string"[index]s=Ok([sourceScanString m index],s)).
   rewrite <-Heap;apply checker_scan_string_source_complete;rewrite Heap;[exact Size|unfold checkerDeclEndpointBudget in Enough;lia].
 - change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_hints"[index]s=Ok([hintsValue m index],s)).
   rewrite <-Heap;eapply invoke_extends;[|apply checker_hints_finite].
   intros c initial result Run;eapply exec_success_more;[|exact Run];unfold checkerDeclEndpointBudget in Enough;lia.
Qed.
Theorem checker_decl_def_complete s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram
 (declInvokeFuel(heap s)index(Nat.max(declPrimitiveBudget(heap s))(checkerDeclEndpointBudget(heap s)))))
 "scan_def"[index]s=Ok(declValue(endpointDeclRead checkerDeclEndpoint)defFields 124(heap s)index,s).
Proof.
 intro Size;apply(endpoint_decl_complete AguaCheckerSourceProgram checkerDeclEndpoint textHintNames);
 [exact checker_primitive_decl_program|exact definition_endpoints|apply checker_decl_endpoint_calls;exact Size|exact checker_decl_def_lookup|lia].
Qed.
Theorem checker_decl_quot_complete s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram
 (declInvokeFuel(heap s)index(Nat.max(declPrimitiveBudget(heap s))(checkerDeclEndpointBudget(heap s)))))
 "scan_quot"[index]s=Ok(declValue(endpointDeclRead checkerDeclEndpoint)quotFields 15(heap s)index,s).
Proof.
 intro Size;apply(endpoint_decl_complete AguaCheckerSourceProgram checkerDeclEndpoint textHintNames);
 [exact checker_primitive_decl_program|exact quotient_endpoints|apply checker_decl_endpoint_calls;exact Size|exact checker_decl_quot_lookup|lia].
Qed.
Print Assumptions checker_decl_def_complete.
Print Assumptions checker_decl_quot_complete.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDeclEndpoints.v').write_text(TEXT)
    print('Generated actual definition and quotient-validator invocations.')


if __name__ == '__main__':
    main()
