#!/usr/bin/env python3
"""Bind complete declaration kind/safety/hint execution to exact original source."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclKindCode AguaLFrontDeclKindExecution AguaLFrontDeclKindAccepted
 AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL AguaLFrontDeclKindCode AguaLFrontDeclKindExecution AguaLFrontDeclKindAccepted.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_kind_definition:AguaCheckerSourceFn@INDEX@=exactDeclKind.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_kind_lookup:lookup AguaCheckerSourceProgram "decl_kind"=Some exactDeclKind.
Proof. rewrite <-checker_decl_kind_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_decl_kind_execution fuel s tag hint height flags:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_kind"[tag;hint;height;flags]s=
 match declKindValues tag hint height flags with Ok values=>Ok(values,s)|Error error=>Error error end.
Proof. apply decl_kind_invoke;exact checker_decl_kind_lookup. Qed.
Local Transparent invoke exec.
Theorem checker_decl_kind_success fuel s tag hint height flags values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_kind"[tag;hint;height;flags]s=Ok(values,final)->
 final=s /\DeclKindAccepted tag hint height flags values.
Proof.
 destruct fuel as[|fuel].
 - unfold invoke;rewrite checker_decl_kind_lookup;discriminate.
 - rewrite checker_decl_kind_execution;destruct(declKindValues tag hint height flags)as[returned|error]eqn:Classify;[|discriminate].
   intro Run;injection Run as Values Final;subst;split;[reflexivity|apply decl_kind_accepted;exact Classify].
Qed.
Print Assumptions checker_decl_kind_execution.
Print Assumptions checker_decl_kind_success.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='decl_kind')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{i//32:03d}').replace('@INDEX@',f'{i:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclKind.v').write_text(text)
 print('Generated complete actual declaration kind, safety, hint and quotient dispatch.')
if __name__=='__main__':main()
