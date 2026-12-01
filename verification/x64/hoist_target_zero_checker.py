#!/usr/bin/env python3
"""Bind the original zeroing call to the exact source target initializer."""
import argparse
from pathlib import Path

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistZero AguaLHoistTargetArray AguaLHoistTargetZero
 AguaCheckerSourceProgram AguaCheckerHoistZero.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistZero AguaLHoistTargetArray AguaLHoistTargetZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_target_zero fuel base count s values final:
 U base+U count<wordModulus->U base+U count<=Z.of_nat(List.length(words(heap s)(tier0 200)))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[base;count;W 0]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\TargetArray(heap final)base(repeat None(Z.to_nat(U count))).
Proof.
 intros Small Room Run.
 destruct(hoist_zero_execution AguaCheckerSourceProgram fuel "hoist_zero" base count(W 0)s values final checker_hoist_zero_lookup Run)as[Values Final].
 split;[exact Values|rewrite Final;cbn[heap locals];split;[reflexivity|]].
 assert(Zero:U(W 0)=0)by(rewrite U_W;reflexivity);rewrite Zero,Z.sub_0_r.
 apply initialized;rewrite Z2Nat.id by exact(proj1(U_range count));assumption.
Qed.
Print Assumptions checker_hoist_target_zero.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistTargetZero.v').write_text(text)
 print('Generated actual zeroing-to-source target initialization.')
if __name__=='__main__':main()
