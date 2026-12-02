#!/usr/bin/env python3
"""Derive returned output ownership from the actual allocation and later calls."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import read_program

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_apply')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame
 AguaLHoistApplyAllocate AguaLHoistApplyTop AguaLRuntimeSelectedReturn
 AguaCheckerIwAlloc AguaCheckerHoistZero AguaCheckerHoistApplyInitial AguaCheckerHoistApplyStages
 AguaCheckerSourceProgram AguaCheckerSourcePartPART.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec U W.
Theorem checker_hoist_apply_owned fuel order total target s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_apply"[order;total;target]s=Ok(values,final)->
 exists out,values=[out]/\(U(frontier(heap final))=U out+U total)%Z.
Proof.
 intro Run;destruct fuel as[|fuel].
 - destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 0)"hoist_apply" AguaCheckerSourceFnINDEX
    [order;total;target]s values final checker_hoist_apply_lookup Run)as(signal & last & Body & Values & Final);discriminate.
 - destruct(checker_hoist_apply_stages fuel order total target s values final Run)
    as(heads & tails & next & out & first & second & third & allocated & zeroHead & cleared & bucketed & Values & Locals & First & Second & Third & Fourth & HeadZero & NextZero & Bucket & Emit).
   destruct(AguaLHoistApplyAllocate.invocation AguaCheckerSourceProgram fuel "iw_alloc"(setLoc third 5 next)total out allocated
    checker_iw_alloc_lookup Fourth)as[Reserved Restored].
   exists out;split;[exact Values|].
   exact(AguaLHoistApplyTop.stages AguaCheckerSourceProgram fuel "hoist_zero" third allocated zeroHead cleared bucketed final
    order target heads tails next total out checker_hoist_zero_lookup Reserved HeadZero NextZero Bucket Emit).
Qed.
Print Assumptions checker_hoist_apply_owned.
'''.replace('PART',f'{index//32:03d}').replace('INDEX',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistApplyOwned.v').write_text(text)
 print('Generated exact original hoist_apply returned output ownership; no compiler invoked.')
if __name__=='__main__':main()
