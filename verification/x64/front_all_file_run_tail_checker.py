#!/usr/bin/env python3
"""Compose the actual interleaved declaration loop with its original terminal return."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontRunCode AguaLFrontAllFileInput AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode AguaCheckerFrontAllFileRunLoop.
Import AguaLFrontRunCode AguaLFrontAllFileInput AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode.
Theorem checker_front_run_all_file_tail input cursor records fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles raw rich:
 AllFileInputLines input cursor records->frontInput(heap s)=input->locals s 0=W(Z.of_nat cursor)->
 Z.of_nat cursor<wordModulus->Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)+List.length records+4<=Datatypes.S fuel)%nat->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls raw)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(frontRunTail "front_line")s=Ok(signal,final)->
 signal=Returned[W 0]/\exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 applyAllFileLines rich records=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw')/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Parsed Input Cursor Fits Size Enough Initial Utf8 Ready Arena Flag Small70 Small71 Run.
 change(bind(exec AguaCheckerSourceProgram(Datatypes.S fuel)(frontRunLoop "front_line")s)
 (fun result=>let '(signal,middle):=result in match signal with Normal=>Ok(Returned[W 0],middle)|_=>Ok(signal,middle)end)=Ok(signal,final))in Run.
 destruct(exec AguaCheckerSourceProgram(Datatypes.S fuel)(frontRunLoop "front_line")s)as[[sig middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 destruct(checker_front_run_all_file_loop input cursor records Parsed(Datatypes.S fuel)s sig middle names levels lists graph persistent scratch handles nameHandles levelHandles raw rich
 Input Cursor Fits Size Enough Initial Utf8 Ready Arena Flag Small70 Small71 Loop)as[Signal Post].
 destruct Signal as[Signal|Signal];subst sig;injection Run as Return Final;subst signal final;split;[reflexivity|exact Post|reflexivity|exact Post].
Qed.
Print Assumptions checker_front_run_all_file_tail.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontAllFileRunTail.v').write_text(HEADER+TEXT)
 print('Generated actual interleaved declaration loop and terminal frontend return.')
if __name__=='__main__':main()
