#!/usr/bin/env python3
"""The actual line-parser fuel budget depends only on immutable input bytes."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLFrontDeclPrimitiveCalls AguaLFrontPrimitiveObjectList
 AguaCheckerFrontDeclEndpoints AguaCheckerFrontDeclNested AguaCheckerFrontLineRecDeclarations
 AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete.
Import AguaL AguaLFrontDeclPrimitiveCalls AguaLFrontPrimitiveObjectList.
Unset Implicit Arguments.
Theorem checker_line_budget_input m mf:bytes mf 243=bytes m 243->checkerLineRecBudget mf=checkerLineRecBudget m.
Proof.
 intro Input;unfold checkerLineRecBudget,checkerLineReaderBudget,checkerLineDeclBudget,checkerLineTextBudget,
 checkerIndBudget,checkerIndChildBudget,checkerRecListBudget,checkerRecBudget,checkerRecChildBudget,
 primitiveObjectListBudget,checkerDeclEndpointBudget,declPrimitiveBudget.
 rewrite Input;reflexivity.
Qed.
Print Assumptions checker_line_budget_input.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontBasicLoopBudget.v').write_text(TEXT)
 print('Generated actual parser-budget invariance from input-byte preservation.')
if __name__=='__main__':main()
