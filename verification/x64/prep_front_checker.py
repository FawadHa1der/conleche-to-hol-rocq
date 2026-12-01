#!/usr/bin/env python3
"""Identify the original prep_front and expose its executed key/search/write trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='prep_front')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLPrepFront AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}
 AguaCheckerPrepFind AguaCheckerDeclDeclares.
Import ListNotations X64Words AguaL AguaLPrepFront.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_prep_front_definition:AguaCheckerSourceFn{index:04d}=exactPrepFront "prep_front" "decl_key" "prep_find".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prep_front_lookup:lookup AguaCheckerSourceProgram "prep_front"=Some(exactPrepFront "prep_front" "decl_key" "prep_find").
Proof. rewrite <-checker_prep_front_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_prep_front fuel pre total out used index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_front"[pre;total;out;used;index]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\
 PrepFrontRun AguaCheckerSourceProgram "decl_key" pre total out used index(heap s)(heap final).
Proof.
 intro Run;exact(prep_front_execution AguaCheckerSourceProgram fuel "prep_front" "decl_key" "prep_find" "decl_declares" "decl_declares_go"
 pre total out used index s values final checker_prep_front_lookup checker_prep_find_lookup checker_decl_declares_lookup checker_decl_declares_rows_lookup Run).
Qed.
Print Assumptions checker_prep_front.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepFront.v').write_text(text)
 print('Generated original prep_front invocation and actual recursive call/write trace.')
if __name__=='__main__':main()
