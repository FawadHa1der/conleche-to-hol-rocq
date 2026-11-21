#!/usr/bin/env python3
"""Construct exact actual blank-line and trailing-whitespace execution from source bytes."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontSourceBlankRun.
Import AguaLFrontSourceBlankRun.
Theorem checker_front_line_blank_source fuel s cursor ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success ScanTypes.LRBlank ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=
 Ok([W 1;W(Z.of_nat ending)],s).
Proof.
 intros Size Enough Parsed;rewrite checker_front_line_run by assumption.
 apply front_line_source_blank;[lia|exact Parsed].
Qed.
Print Assumptions checker_front_line_blank_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontBlankSource.v').write_text(HEADER+TEXT)
 print('Generated original blank-line and trailing-whitespace source execution.')
if __name__=='__main__':main()
