#!/usr/bin/env python3
"""Lift the original terminal preparation execution to the complete source arena."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontFullDeclarationArena
 AguaLFrontParamPutRoom AguaLPrepareOutput AguaLPrepCopyGeometry AguaLPrepBackSource AguaLPreparePublicationState AguaLPreparePublishedArena
 AguaCheckerPrepareCopyBack AguaCheckerPrepareCopyBackRoom AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom
 AguaLPrepareOutput AguaLPrepCopyGeometry AguaLPrepBackSource AguaLPreparePublicationState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_prepare_published_source names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (declarations output:list Declaration) fuel s out count buffer signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)declarations->
 PreparationOutput(heap s)out(W 0)declarations output->U count=Z.of_nat(List.length output)->
 locals s 2%nat=out->locals s 5%nat=count->locals s 6%nat=buffer->
 CopyWorkspace(heap s)out buffer count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareCopyBack s=Ok(signal,final)->
 signal=Returned[W 0]/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)output.
Proof.
 intros Before Params Arena Output Count OutLocal CountLocal BufferLocal CopyGeometry Run.
 assert(Small:1+8*U count<wordModulus).
 { pose proof(proj1(proj2 CopyGeometry))as BufferBound;pose proof(U_range buffer);unfold wordModulus in BufferBound|-*;lia. }
 pose proof(checker_prepare_copy_back_capacity fuel s out count buffer signal final OutLocal CountLocal BufferLocal Small Run)as BackGeometry.
 destruct(checker_prepare_copy_back_execution fuel s out count buffer signal final OutLocal CountLocal BufferLocal Run)as[Signal[Final Room]].
 assert(Memory:heap final=publication(heap s)out buffer count)by exact Final.
 destruct(checker_prepare_copy_back_fields fuel s out count buffer signal final OutLocal CountLocal BufferLocal CopyGeometry BackGeometry Run)as[Header Fields].
 assert(After:TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw).
 { rewrite Memory;exact(source names levels lists graph persistent scratch(heap s)out buffer count handles nameHandles levelHandles raw Before). }
 assert(AfterParams:ParamReady(heap final))by(rewrite Memory;apply ready;exact Params).
 split;[exact Signal|split;[exact After|split;[exact AfterParams|]]].
 apply(AguaLPreparePublishedArena.arena levels levels(heap s)(heap final)declarations output out count).
 - rewrite Memory;exact(readback names levels lists graph persistent scratch(heap s)out buffer count handles nameHandles levelHandles raw Before).
 - exact Params.
 - exact AfterParams.
 - rewrite Memory;apply prefix.
 - rewrite Memory,header;lia.
 - exact Arena.
 - exact Output.
 - exact Count.
 - exact Header.
 - exact Fields.
Qed.
Print Assumptions checker_prepare_published_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPreparePublishedSource.v').write_text(text)
 print('Generated original terminal publication to complete reordered source arena.')
if __name__=='__main__':main()
