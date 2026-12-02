#!/usr/bin/env python3
"""Join the exact original bucket loop to its source linked-list representation."""
import argparse
from pathlib import Path
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL SourceHoistTargetBounds AguaLHoistBucketState AguaLHoistBucketSource
 AguaLHoistFrame AguaCheckerHoistBucketLoop AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLHoistBucketState.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_bucket_source fuel target total heads tails next targets s values final:
 BucketState(heap s)target heads tails next total targets 0->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_bucket"[target;total;heads;tails;next;W 0]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\AguaLHoistFrame.HoistFrame(heap s)(heap final)/\
 BucketState(heap final)target heads tails next total targets(List.length targets).
Proof.
 intros Initial Bound Run;destruct(checker_hoist_bucket_trace fuel target total heads tails next(W 0)s values final Run)
 as[Values[Locals Trace]].
 split;[exact Values|split;[exact Locals|split]].
 - exact(AguaLHoistBucketSource.frame target total heads tails next(W 0)(heap s)(heap final)Trace).
 - exact(AguaLHoistBucketSource.trace target total heads tails next(W 0)(heap s)(heap final)Trace targets 0
   ltac:(rewrite U_W;reflexivity)Initial Bound).
Qed.
Print Assumptions checker_hoist_bucket_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBucketSource.v').write_text(TEXT)
 print('Generated original bucket source-representation composition; no compiler invoked.')
if __name__=='__main__':main()
