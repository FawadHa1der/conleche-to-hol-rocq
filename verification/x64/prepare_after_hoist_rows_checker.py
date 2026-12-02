#!/usr/bin/env python3
"""Allocate staging and publish complete ordered rows from the actual hoist result."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);body=next(f[3]for f in functions if f[0]=='prepare_prelude')
 for _ in range(10):
  if body[0]!='seq':raise ValueError('original preparation tail changed')
  body=body[2]
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom AguaLFrontHighControlFrame AguaLFrontHighControlState
 AguaLHoistOrderedRows AguaLHoistOrderedArrayFrame AguaLIwAllocStrong AguaLAllocationFrame AguaLPrepareOutput AguaLPrepareOutputArray AguaLPrepCopyGeometry AguaLRuntimeSelectedReturn
 AguaCheckerPrepareAfterHoist AguaCheckerIwAlloc AguaCheckerPrepareCopyBack AguaCheckerPreparePublishedRows AguaCheckerPrepareFrontRest AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom
 AguaLFrontHighControlFrame AguaLFrontHighControlState AguaLHoistOrderedRows AguaLAllocationFrame AguaLPrepareOutput AguaLPrepCopyGeometry AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_prepare_after_hoist_rows names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (output:list Declaration) fuel s out count signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 ParamReady(heap s)->OrderedRows levels(heap s)out output->U count=Z.of_nat(List.length output)->
 U count<576460752303423488->U out+U count<=U(readWord(heap s)(tier0 1)(W 200))->
 locals s 2%nat=out->locals s 5%nat=count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterHoist s=Ok(signal,final)->
 signal=Returned[W 0]/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)output.
Proof.
 intros Before Params Rows Count Small Owned LocalOut LocalCount Run.
 rewrite checker_prepare_after_hoist_definition in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[6%nat]"iw_alloc"
 [Binary X64CompilerBin.BMul(Const(W 8))(Var 5)]_ s[mul(W 8)count]signal final
 ltac:(cbn[evalArgs evalE evalBin bind];rewrite LocalCount;reflexivity)Run)
 as(values & allocated & Allocate & Tail).
 destruct(checker_iw_alloc fuel s(mul(W 8)count)values allocated Allocate)
 as(buffer & Values & Base & Allocated & Room & NoWrap & Frontier & Frame & Workspace).
 subst values;cbn[setLocs]in Tail.
 assert(Amount:U(mul(W 8)count)=8*U count).
 { rewrite mul_unsigned,(proj2(proj2 constants));apply Z.mod_small;pose proof(U_range count);unfold wordModulus;lia. }
 assert(Locals:locals allocated=locals s)by(rewrite Allocated;reflexivity).
 assert(After:TenSourceState names levels lists graph persistent scratch(heap allocated)handles nameHandles levelHandles raw)
 by exact(high_control_source names levels lists graph persistent scratch(heap s)(heap allocated)handles nameHandles levelHandles raw Before Frame).
 assert(AfterParams:ParamReady(heap allocated))by exact(high_control_parameters _ _ Frame Params).
 pose proof(AguaLIwAllocStrong.invocation AguaCheckerSourceProgram fuel "iw_alloc" s(mul(W 8)count)[buffer]allocated
  checker_iw_alloc_lookup Allocate)as Strong.
 assert(AfterRows:OrderedRows levels(heap allocated)out output).
 { exact(AguaLHoistOrderedArrayFrame.frame names levels lists graph persistent scratch handles nameHandles levelHandles raw
    (heap s)(heap allocated)out output Before Params(allocation_hoist _ _ Strong)Workspace Rows). }
 assert(Geometry:CopyWorkspace(heap allocated)out buffer count).
 { split;[rewrite Base;exact Owned|split;[rewrite <-Amount;exact NoWrap|rewrite Workspace,<-Amount;exact Room]]. }
 apply(checker_prepare_published_rows names levels lists graph persistent scratch handles nameHandles levelHandles raw output
 fuel(setLoc allocated 6 buffer)out count buffer signal final After AfterParams AfterRows Count).
 - cbn[locals setLoc];rewrite Locals;exact LocalOut.
 - cbn[locals setLoc];rewrite Locals;exact LocalCount.
 - reflexivity.
 - exact Geometry.
 - exact Tail.
Qed.
Print Assumptions checker_prepare_after_hoist_rows.
'''.replace('BODY',Encoder('AguaCheckerSource',data).stmt(body))
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareAfterHoistRows.v').write_text(text)
 print('Generated original staging allocation and complete ordered-row publication.')
if __name__=='__main__':main()
