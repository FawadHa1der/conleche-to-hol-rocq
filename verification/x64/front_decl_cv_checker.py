#!/usr/bin/env python3
"""Bind the complete declaration constant-value loader to the exact pinned source."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCvCode AguaLFrontDeclCvRun AguaLFrontDeclCvAccepted
 AguaCheckerSourceProgram AguaCheckerFrontIdDecoding AguaCheckerFrontExpression AguaCheckerFrontSparseRead @PART@.
Import ListNotations X64Words AguaL AguaLFrontDeclCvCode AguaLFrontDeclCvRun AguaLFrontDeclCvAccepted.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_decl_cv_definition:AguaCheckerSourceFn@INDEX@=exactDeclCv "name_get" "expr_get" "lp_put".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_cv_lookup:lookup AguaCheckerSourceProgram "decl_cv"=Some(exactDeclCv "name_get" "expr_get" "lp_put").
Proof. rewrite <-checker_decl_cv_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_decl_cv_calls fuel s n ps ty values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_cv"[n;ps;ty]s=Ok(values,final)->
 n<>W 18446744073709551615 /\ty<>W 18446744073709551615 /\exists nh th pv,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_get"[n]s=Ok([nh],s) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[ty]s=Ok([th],s) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lp_put"[ps]s=Ok(pv,final) /\
 values=[nh;th;hd(W 0)pv;hd(W 0)(tl pv)].
Proof.
 apply decl_cv_accepted with(nameFind:="nsp_find")(exprFind:="esp_find");
 [exact checker_decl_cv_lookup|exact checker_name_get_lookup|exact checker_nsp_find_lookup|
 exact checker_expr_get_lookup|exact checker_esp_find_lookup].
Qed.
Print Assumptions checker_decl_cv_calls.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='decl_cv')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontDeclCv.v').write_text(TEXT.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}'))
    print('Generated exact original declaration constant-value loading and derived child calls.')
if __name__=='__main__':main()
