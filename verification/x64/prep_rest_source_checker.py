#!/usr/bin/env python3
"""Join the original suffix traversal to exact remaining-source output and count."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestSource AguaLPrepRestUsed
 AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaCheckerPrepRest AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W prepRestResult.
Theorem checker_prep_rest_source (done pending declarations:list Declaration) fuel s count out used next index values final:
 declarations=done++pending->U index=Z.of_nat(List.length done)->U count=Z.of_nat(List.length declarations)->
 PreparationWorkspace(heap s)out used count->U next<=U index->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_rest"[count;out;used;next;index]s=Ok(values,final)->
 exists emitted,values=[emitted]/\locals final=locals s/\
 U emitted=U next+Z.of_nat(List.length(preparationRemaining(heap s)used(List.length done)pending))/\
 preparationRemaining(heap final)used(List.length done)pending=preparationRemaining(heap s)used(List.length done)pending/\
 PreparationOutput(heap final)out next declarations(preparationRemaining(heap s)used(List.length done)pending).
Proof.
 intros Split Index Count Geometry Order Run.
 assert(End:U index+Z.of_nat(List.length pending)=U count)by(rewrite Count,Split,app_length,Nat2Z.inj_add;lia).
 assert(Steps:Z.to_nat(U count-U index)=List.length pending)by(replace(U count-U index)with(Z.of_nat(List.length pending))by lia;apply Nat2Z.id).
 destruct(prep_rest_execution AguaCheckerSourceProgram fuel "prep_rest" count out used next index s values final checker_prep_rest_lookup Run)as[Values Final].
 rewrite Steps in Values,Final;subst final;cbn[heap locals].
 destruct(AguaLPrepRestSource.source pending done declarations(heap s)out used count next index Split Index Count Geometry Order)as[Size Output].
 exists(fst(prepRestResult(List.length pending)(heap s)out used next index)).
 split;[exact Values|split;[reflexivity|split;[exact Size|split;[|exact Output]]]].
 apply(AguaLPrepRestUsed.remaining(List.length pending)(heap s)out used count next index(List.length done)pending Geometry ltac:(lia)Order).
 rewrite Nat2Z.inj_add;lia.
Qed.
Print Assumptions checker_prep_rest_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepRestSource.v').write_text(text)
 print('Generated original suffix call exact source output and emitted count.')
if __name__=='__main__':main()
