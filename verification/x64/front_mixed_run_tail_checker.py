#!/usr/bin/env python3
"""Compose the actual frontend loop and its final return."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontRunCode AguaLFrontMixedInput AguaLFrontTenSourceState AguaLFrontMixedRecord
 AguaCheckerFrontMixedHistory AguaCheckerFrontMixedRunLoop.
Import AguaLFrontRunCode AguaLFrontMixedInput AguaLFrontTenSourceState AguaLFrontMixedRecord.
Theorem checker_front_run_mixed_tail input cursor records fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles st:
 MixedInputLines input cursor records->frontInput(heap s)=input->locals s 0=W(Z.of_nat cursor)->
 Z.of_nat cursor<wordModulus->Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)+List.length records+2<=Datatypes.S fuel)%nat->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(frontRunTail "front_line")s=Ok(signal,final)->
 signal=Returned[W 0] /\exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st',applyMixedLines st records=inr st' /\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' st' /\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Parsed Input Cursor Fits Size Enough Initial Run.
 change(bind(exec AguaCheckerSourceProgram(Datatypes.S fuel)(frontRunLoop "front_line")s)
 (fun result=>let '(signal,middle):=result in match signal with Normal=>Ok(Returned[W 0],middle)|_=>Ok(signal,middle)end)=Ok(signal,final))in Run.
 destruct(exec AguaCheckerSourceProgram(Datatypes.S fuel)(frontRunLoop "front_line")s)as[[sig middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 destruct(checker_front_run_mixed_loop input cursor records Parsed(Datatypes.S fuel)s sig middle names levels lists graph persistent scratch handles nameHandles levelHandles st
 Input Cursor Fits Size Enough Initial Loop)as[Signal Post].
 destruct Signal as[Signal|Signal];subst sig;injection Run as Return Final;subst signal final;split;[reflexivity|exact Post|reflexivity|exact Post].
Qed.
Print Assumptions checker_front_run_mixed_tail.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontMixedRunTail.v').write_text(HEADER+TEXT)
 print('Generated actual loop and frontend return composition.')
if __name__=='__main__':main()
