#!/usr/bin/env python3
"""Bind original hoist_emit to the exact chain/own-row/recursive trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_emit')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistEmitLoop AguaCheckerHoistChainLoop AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLHoistEmitLoop.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_emit_definition:AguaCheckerSourceFn{index:04d}=exactLoop "hoist_emit" "hoist_chain".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_emit_lookup:lookup AguaCheckerSourceProgram "hoist_emit"=Some(exactLoop "hoist_emit" "hoist_chain").
Proof. rewrite <-checker_hoist_emit_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_emit_trace fuel order total target heads next out cursor index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_emit"[order;total;target;heads;next;out;cursor;index]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\EmitRun order total target heads next out cursor index(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_emit" "hoist_chain" order total target heads next out cursor index s values final
 checker_hoist_emit_lookup checker_hoist_chain_lookup Run).
Qed.
Print Assumptions checker_hoist_emit_trace.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistEmitLoop.v').write_text(text)
 print('Generated original hoist_emit exact binding and trace; no compiler invoked.')
if __name__=='__main__':main()
