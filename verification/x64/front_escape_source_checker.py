#!/usr/bin/env python3
"""Connect the actual checker esc_one call to the exact source scanner."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact actual checker escape-call correspondence to the source scanner.
    The supplied ending and lookahead-word bounds remain explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontEscapeModel
 AguaLFrontPhysicalEscape AguaLFrontSourceEscapeResult ScanEscapeStep ScanFastEscapeOne
 AguaCheckerSourceProgram AguaCheckerFrontEscape.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontEscapeModel
 AguaLFrontPhysicalEscape AguaLFrontSourceEscapeResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque word U W AguaCheckerSourceProgram.
Theorem checker_escape_indexed fuel state index ending values final :
 Z.of_nat ending<wordModulus -> Z.of_nat(index+11)<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel) "esc_one"
  [W(Z.of_nat index);W(Z.of_nat ending)]state=Ok(values,final) ->
 values=indexedEscapeWords(ScanFastEscapeOne.escape(firstn ending(frontInput(heap state)))index) /\ final=state.
Proof.
 intros End Room Run;destruct(checker_esc_one _ _ _ _ _ _ Run)as[Values Final].
 split;[rewrite Values;apply physical_escape_indexed;assumption|exact Final].
Qed.
Theorem checker_escape_source fuel state index ending values final d rest :
 Z.of_nat ending<wordModulus -> Z.of_nat(index+11)<wordModulus ->
 skipn(Datatypes.S index)(firstn ending(frontInput(heap state)))=d::rest ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel) "esc_one"
  [W(Z.of_nat index);W(Z.of_nat ending)]state=Ok(values,final) ->
 eraseEscapeWords(firstn ending(frontInput(heap state)))values=ScanEscapeStep.afterSlash d rest /\ final=state.
Proof.
 intros End Room Suffix Run;destruct(checker_esc_one _ _ _ _ _ _ Run)as[Values Final].
 split;[rewrite Values;apply physical_escape_after_slash;assumption|exact Final].
Qed.
Print Assumptions checker_escape_indexed.
Print Assumptions checker_escape_source.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontEscapeSource.v').write_text(TEXT)
    print('Generated actual escape-call source correspondence.')

if __name__=='__main__':main()
