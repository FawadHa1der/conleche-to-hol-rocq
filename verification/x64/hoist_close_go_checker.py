#!/usr/bin/env python3
"""Bind the exact literal closure loop to its successful dependency-call trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_close_go')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistCloseGo AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLHoistCloseGo.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_close_go_definition:AguaCheckerSourceFn{index:04d}=exactCloseGo "hoist_close_go" "hoist_deps_of".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_close_go_lookup:lookup AguaCheckerSourceProgram "hoist_close_go"=Some(exactCloseGo "hoist_close_go" "hoist_deps_of").
Proof. rewrite <-checker_hoist_close_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_close_go_trace fuel index order target stack count s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_close_go"[index;order;target;stack;count]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\CloseRun AguaCheckerSourceProgram "hoist_deps_of" index order target stack count(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_close_go" "hoist_deps_of" index order target stack count s values final checker_hoist_close_go_lookup Run).
Qed.
Print Assumptions checker_hoist_close_go_trace.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistCloseGo.v').write_text(text)
 print('Generated exact literal closure loop and successful dependency-call trace.')
if __name__=='__main__':main()
