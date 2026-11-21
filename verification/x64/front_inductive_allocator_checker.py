#!/usr/bin/env python3
"""Bind exact inductive allocator guard, geometry and lifetime proofs to pinned dind_alloc."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontInductiveAllocCode AguaLFrontInductiveAllocReady AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontInductiveAllocCode AguaLFrontInductiveAllocReady.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_alloc_definition:AguaCheckerSourceFn@INDEX@=exactInductiveAlloc.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_alloc_lookup:lookup AguaCheckerSourceProgram "dind_alloc"=Some exactInductiveAlloc.
Proof. rewrite <-checker_inductive_alloc_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub.
Theorem checker_inductive_alloc_ready fuel s size returned final:
 ParamReady(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"dind_alloc"[size]s=Ok(returned,final)->
 locals final=locals s /\exists base,returned=[base] /\
 U base=U(readWord(heap s)(tier0 68)(W 0))+1 /\
 U(readWord(heap final)(tier0 68)(W 0))=U(readWord(heap s)(tier0 68)(W 0))+U size /\
 ParamReady(heap final)/\ParamWriteFrame(heap s)(heap final)/\ParamArrayFrame(heap s)(heap final)/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0)).
Proof. apply inductive_alloc_ready_execution;exact checker_inductive_alloc_lookup. Qed.
Print Assumptions checker_inductive_alloc_ready.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 index=next(i for i,f in enumerate(functions)if f[0]=='dind_alloc')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveAllocator.v').write_text(text)
 print('Generated exact pinned dind_alloc guard-derived no-wrap allocation and arena lifetime proof.')
if __name__=='__main__':main()
