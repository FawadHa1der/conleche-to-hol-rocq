#!/usr/bin/env python3
"""Bind the exact original nat_mad to its physical arbitrary-precision value theorem."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLFrontNatMadWords AguaLFrontNatMadValue AguaCheckerSourceProgram AguaCheckerFrontNatArithmetic.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLFrontNatMadWords AguaLFrontNatMadValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_nat_mad_value fuel s offset length multiplier carry returned final:
 U(poolIndex offset)+U length<1099511627776->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_mad"[offset;length;multiplier;carry]s=Ok(returned,final)->
 locals final=locals s /\exists value,returned=[value] /\
 limbValueZ(poolWords(heap final)offset length)+wordModulus^(U length)*U value=
 limbValueZ(poolWords(heap s)offset length)*U multiplier+U carry.
Proof. apply nat_mad_invoke_value;exact checker_nat_mad_lookup. Qed.
Print Assumptions checker_nat_mad_value.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNatMemory.v').write_text(TEXT)
 print('Generated actual original nat_mad full physical arbitrary-precision value theorem.')
if __name__=='__main__':main()
