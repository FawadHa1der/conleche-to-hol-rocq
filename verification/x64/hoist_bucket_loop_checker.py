#!/usr/bin/env python3
"""Bind original hoist_bucket to its exact physical append trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_bucket')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistBucketLoop AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLHoistBucketLoop.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_bucket_definition:AguaCheckerSourceFn{index:04d}=exactLoop "hoist_bucket".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_bucket_lookup:lookup AguaCheckerSourceProgram "hoist_bucket"=Some(exactLoop "hoist_bucket").
Proof. rewrite <-checker_hoist_bucket_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_bucket_trace fuel target count heads tails next index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_bucket"[target;count;heads;tails;next;index]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\BucketRun target count heads tails next index(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_bucket" target count heads tails next index s values final checker_hoist_bucket_lookup Run).
Qed.
Print Assumptions checker_hoist_bucket_trace.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBucketLoop.v').write_text(text)
 print('Generated original hoist_bucket literal and exact physical append trace; no compiler invoked.')
if __name__=='__main__':main()
