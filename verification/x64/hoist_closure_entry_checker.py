#!/usr/bin/env python3
"""Bind the exact literal closure entry to its root-mark and loop-call trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_closure')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistClosureEntry AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistClosureEntry.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_closure_definition:AguaCheckerSourceFn{index:04d}=exactClosure "hoist_close_go".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_closure_lookup:lookup AguaCheckerSourceProgram "hoist_closure"=Some(exactClosure "hoist_close_go").
Proof. rewrite <-checker_hoist_closure_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_closure_trace fuel index root order target stack s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_closure"[index;root;order;target;stack]s=Ok(values,final)->
 locals final=locals s/\\
 ((readWord(heap s)(tier0 200)(add target root)<>W 0/\\values=[W 0]/\\heap final=heap s)\\/
 (readWord(heap s)(tier0 200)(add target root)=W 0/\\
 exists innerFuel start returned after,
 heap start=entryMemory(heap s)index root target stack/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram innerFuel)"hoist_close_go"[index;order;target;stack;W 1]start=Ok(returned,after)/\\
 values=[hd(W 0)returned]/\\heap final=heap after)).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_closure" "hoist_close_go" index root order target stack s values final checker_hoist_closure_lookup Run).
Qed.
Print Assumptions checker_hoist_closure_trace.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistClosureEntry.v').write_text(text)
 print('Generated exact literal closure entry and root-mark loop-call trace.')
if __name__=='__main__':main()
