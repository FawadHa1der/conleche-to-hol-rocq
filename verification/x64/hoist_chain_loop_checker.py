#!/usr/bin/env python3
"""Bind original hoist_chain to its exact post-write next-pointer trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_chain')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistChainLoop AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLHoistChainLoop.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_chain_definition:AguaCheckerSourceFn{index:04d}=exactLoop "hoist_chain".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_chain_lookup:lookup AguaCheckerSourceProgram "hoist_chain"=Some(exactLoop "hoist_chain").
Proof. rewrite <-checker_hoist_chain_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_chain_trace fuel order next out cursor link s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_chain"[order;next;out;cursor;link]s=Ok(values,final)->
 exists finalCursor,values=[finalCursor]/\\locals final=locals s/\\ChainRun order next out cursor link(heap s)finalCursor(heap final).
Proof. intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_chain" order next out cursor link s values final checker_hoist_chain_lookup Run). Qed.
Print Assumptions checker_hoist_chain_trace.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistChainLoop.v').write_text(text)
 print('Generated original hoist_chain exact binding and write trace; no compiler invoked.')
if __name__=='__main__':main()
