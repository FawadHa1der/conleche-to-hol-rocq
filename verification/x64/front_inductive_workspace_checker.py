#!/usr/bin/env python3
"""Bind actual inductive workspace reset, both allocators and one-word append to physical lifetime proofs."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkReset
 AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushExecution AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkReset
 AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_work_reset_definition:AguaCheckerSourceFn@RESET@=exactWorkReset.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_work_records_definition:AguaCheckerSourceFn@RECORDS@=exactWorkAlloc 70.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_work_lists_definition:AguaCheckerSourceFn@LISTS@=exactWorkAlloc 71.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_work_push_definition:AguaCheckerSourceFn@PUSH@=exactWorkPush 71 "ifl_alloc".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_work_reset_lookup:lookup AguaCheckerSourceProgram "if_reset"=Some exactWorkReset.
Proof. rewrite <-checker_work_reset_definition;vm_compute;reflexivity. Qed.
Definition checkerWorkArray(records:bool):nat:=if records then 70%nat else 71%nat.
Definition checkerWorkAllocate(records:bool):=if records then "ifr_alloc" else "ifl_alloc".
Theorem checker_work_allocate_lookup records:
 lookup AguaCheckerSourceProgram(checkerWorkAllocate records)=Some(exactWorkAlloc(checkerWorkArray records)).
Proof. destruct records;cbn[checkerWorkAllocate checkerWorkArray];[rewrite <-checker_work_records_definition|rewrite <-checker_work_lists_definition];vm_compute;reflexivity. Qed.
Theorem checker_work_push_lookup:lookup AguaCheckerSourceProgram "ifl_push"=Some(exactWorkPush 71 "ifl_alloc").
Proof. rewrite <-checker_work_push_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_workspace_reset fuel s returned final:
 WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"if_reset"[]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\WorkReady(heap final)70/\WorkReady(heap final)71/\
 readWord(heap final)(tier0 70)(W 0)=W 0/\readWord(heap final)(tier0 71)(W 0)=W 0/\
 WordStoreFrame[70;71]%nat(heap s)(heap final).
Proof.
 intros Small70 Small71 Run.
 destruct(work_reset_success AguaCheckerSourceProgram fuel "if_reset" s returned final checker_work_reset_lookup Run)
 as(Returned & Locals & Heap & Bound70 & Bound71).
 split;[exact Returned|split;[exact Locals|rewrite Heap;apply work_reset_ready;assumption]].
Qed.
Theorem checker_inductive_workspace_allocate records fuel s size returned final:
 WorkReady(heap s)(checkerWorkArray records)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(checkerWorkAllocate records)[size]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\
 U base=U(readWord(heap s)(tier0(checkerWorkArray records))(W 0))+1/\
 U(readWord(heap final)(tier0(checkerWorkArray records))(W 0))=U(readWord(heap s)(tier0(checkerWorkArray records))(W 0))+U size/\
 WorkReady(heap final)(checkerWorkArray records)/\WordStoreFrame[checkerWorkArray records](heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)(checkerWorkArray records)(readWord(heap s)(tier0(checkerWorkArray records))(W 0)).
Proof. apply work_alloc_ready_execution;apply checker_work_allocate_lookup. Qed.
Theorem checker_inductive_list_push fuel s value returned final:
 WorkReady(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ifl_push"[value]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\U base=U(readWord(heap s)(tier0 71)(W 0))+1/\
 U(readWord(heap final)(tier0 71)(W 0))=U base/\readWord(heap final)(tier0 71)base=value/\
 WorkReady(heap final)71/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof. apply work_push_execution with(allocate:="ifl_alloc");[exact checker_work_push_lookup|exact(checker_work_allocate_lookup false)]. Qed.
Print Assumptions checker_inductive_workspace_reset.
Print Assumptions checker_inductive_workspace_allocate.
Print Assumptions checker_inductive_list_push.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={key:next(i for i,f in enumerate(functions)if f[0]==name)for key,name in [('RESET','if_reset'),('RECORDS','ifr_alloc'),('LISTS','ifl_alloc'),('PUSH','ifl_push')]}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({n//32 for n in indices.values()})))
 for key,i in indices.items():text=text.replace('@'+key+'@',f'{i:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveWorkspace.v').write_text(text)
 print('Generated exact original workspace reset, both allocators and physical list append lifetime.')
if __name__=='__main__':main()
