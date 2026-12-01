#!/usr/bin/env python3
"""Match the exact original iw_alloc implementation and expose its derived physical frontier."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='iw_alloc')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontHighControlFrame AguaLIwAlloc AguaLIwAllocFrame
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontHighControlFrame AguaLIwAlloc AguaLIwAllocFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_iw_alloc_definition:AguaCheckerSourceFn{index:04d}=exactIwAlloc.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_iw_alloc_lookup:lookup AguaCheckerSourceProgram "iw_alloc"=Some exactIwAlloc.
Proof. rewrite <-checker_iw_alloc_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W iwAllocMemory.
Theorem checker_iw_alloc fuel s amount values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[amount]s=Ok(values,final)->
 exists base,values=[base]/\\base=readWord(heap s)(tier0 1)(W 200)/\\
 final=State(iwAllocMemory(heap s)base amount)(locals s)/\\
 U base+U amount<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\\U base+U amount<wordModulus/\\
 U(readWord(heap final)(tier0 1)(W 200))=U base+U amount/\\HighControlFrame(heap s)(heap final)/\\
 words(heap final)(tier0 200)=words(heap s)(tier0 200).
Proof.
 intro Run;destruct(iw_alloc_execution AguaCheckerSourceProgram fuel "iw_alloc" s amount values final checker_iw_alloc_lookup Run)
 as(base & Values & Base & Final & Bound & NoWrap & Header).
 exists base;split;[exact Values|split;[exact Base|split;[exact Final|split;[exact Bound|split;[exact NoWrap|]]]]].
 rewrite Final;cbn[heap];split;[exact(iw_alloc_new_frontier(heap s)base amount Header NoWrap)|].
 exact(conj(iw_alloc_high_control(heap s)base amount)(iw_alloc_workspace(heap s)base amount)).
Qed.
Print Assumptions checker_iw_alloc.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerIwAlloc.v').write_text(text)
 print('Generated original preparation workspace allocation and no-wrap frontier.')
if __name__=='__main__':main()
