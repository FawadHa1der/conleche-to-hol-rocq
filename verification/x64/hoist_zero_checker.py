#!/usr/bin/env python3
"""Prove actual hoist_zero clears the allocated preparation workspace and retains all other cells."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_zero')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontLowArrayFrame AguaLHoistZero AguaLHoistZeroMemory AguaLHoistZeroFrame
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontLowArrayFrame AguaLHoistZero AguaLHoistZeroMemory AguaLHoistZeroFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_zero_definition:AguaCheckerSourceFn{index:04d}=exactHoistZero "hoist_zero".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_zero_lookup:lookup AguaCheckerSourceProgram "hoist_zero"=Some(exactHoistZero "hoist_zero").
Proof. rewrite <-checker_hoist_zero_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W hoistZeroMemory.
Theorem checker_hoist_zero fuel s base count values final:
 U base+U count<wordModulus->U base+U count<=Z.of_nat(List.length(words(heap s)(tier0 200)))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[base;count;W 0]s=Ok(values,final)->
 values=[W 0]/\\LowArrayFrame(heap s)(heap final)/\\
 (forall offset,U offset<U count->readWord(heap final)(tier0 200)(add base offset)=W 0)/\\
 (forall address,(U address<U base\\/U base+U count<=U address)->readWord(heap final)(tier0 200)address=readWord(heap s)(tier0 200)address)/\\
 (forall a,List.length(words(heap final)a)=List.length(words(heap s)a))/\\(forall a,bytes(heap final)a=bytes(heap s)a).
Proof.
 intros Small Room Run.
 destruct(hoist_zero_execution AguaCheckerSourceProgram fuel "hoist_zero" base count(W 0)s values final checker_hoist_zero_lookup Run)
 as[Values Final];subst final;cbn[heap];change(U(W 0))with 0.
 replace(U count-0)with(U count)by lia.
 assert(Count:Z.of_nat(Z.to_nat(U count))=U count)by(apply Z2Nat.id;pose proof(U_range count);lia).
 split;[exact Values|split;[apply hoist_zero_low_arrays|split]].
 - intros offset Inside;change(add base offset)with(W(U base+U offset)).
   replace(U base+U offset)with(U base+U(W 0)+U offset)by(change(U(W 0))with 0;lia).
   apply hoist_zero_memory_written;rewrite ?Count;change(U(W 0))with 0;pose proof(U_range offset);lia.
 - split.
   + intros address Outside;apply hoist_zero_memory_outside;rewrite Count;change(U(W 0))with 0;lia.
   + split;[intro a;apply hoist_zero_sizes|intro a;apply hoist_zero_bytes].
Qed.
Print Assumptions checker_hoist_zero.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistZero.v').write_text(text)
 print('Generated exact preparation workspace zeroing and old-cell lifetime.')
if __name__=='__main__':main()
