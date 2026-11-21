#!/usr/bin/env python3
"""Derive finite mixed name/universe/expression/header source execution directly from the actual front_run loop."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontMixedInput
 AguaLFrontTenSourceState AguaLFrontMixedRecord AguaCheckerFrontMixedHistory AguaCheckerFrontWholeMixedSource AguaCheckerFrontBasicLoopBudget.
Import AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontMixedInput AguaLFrontTenSourceState AguaLFrontMixedRecord.
Local Opaque U W add frontRunIteration.
Theorem checker_front_run_mixed_loop input cursor records:
 MixedInputLines input cursor records->
 forall fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles st,
 frontInput(heap s)=input->locals s 0=W(Z.of_nat cursor)->Z.of_nat cursor<wordModulus->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)+List.length records+2<=fuel)%nat->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 exec AguaCheckerSourceProgram fuel(frontRunLoop "front_line")s=Ok(signal,final)->
 (signal=Normal \/signal=Returned[W 0]) /\exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st',
 applyMixedLines st records=inr st' /\TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' st' /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intro Parsed;induction Parsed as[cursor Done|cursor record Parsed|cursor record ending rest Nonzero Parsed Tail IH];
 intros fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles st Input Cursor Fits Size Enough Initial Run.
 - destruct fuel as[|fuel];[discriminate|].
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(Outside:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=false).
   { apply Z.ltb_ge;rewrite <-line_input_length,Input;lia. }
   rewrite Outside in Run;injection Run as Signal Final;subst signal final.
   split;[left;reflexivity|];exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,st;split;[reflexivity|];split;[exact Initial|reflexivity].
 - destruct(mixed_scan_progress input cursor record 0 Parsed)as[Inside Progress].
   destruct fuel as[|[|[|fuel]]];cbn[List.length]in Enough;try lia.
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(InBounds:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=true).
   { apply Z.ltb_lt;rewrite <-line_input_length,Input;lia. }
   rewrite InBounds in Run.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
   (frontRunIteration "front_line")s)as[[sig middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(front_run_iteration_call _ _ _ _ _ _ Body)as[returned[built Call]].
   assert(LineParsed:ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat cursor))))=
   Success(mixedScanLine record)0).
   { rewrite word_constant_value by lia;rewrite Nat2Z.id,Input;exact Parsed. }
   destruct(checker_front_line_mixed_source names levels lists graph persistent scratch fuel s(W(Z.of_nat cursor))record 0 returned built handles nameHandles levelHandles st
   Size ltac:(lia)LineParsed Initial ltac:(rewrite <-Cursor;exact Call))
   as(Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & st' & Applied & After & Decls & Bytes).
   subst returned.
   pose proof(front_run_iteration_eof AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"s built Call)as Iteration.
   rewrite Iteration in Body;injection Body as Signal Middle;subst sig middle;injection Run as Signal Final;subst signal final.
   split;[right;reflexivity|];exists names',levels',lists',graph',persistent',scratch',handles',nameHandles',levelHandles',st'.
   split;[cbn[applyMixedLines];rewrite Applied;reflexivity|];split;[exact After|exact Bytes].
 - destruct(mixed_scan_progress input cursor record ending Parsed)as[Inside[Zero|Progress]];[contradiction|].
   destruct fuel as[|[|[|fuel]]];cbn[List.length]in Enough;try lia.
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(InBounds:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=true).
   { apply Z.ltb_lt;rewrite <-line_input_length,Input;lia. }
   rewrite InBounds in Run.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
   (frontRunIteration "front_line")s)as[[sig middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(front_run_iteration_call _ _ _ _ _ _ Body)as[returned[built Call]].
   assert(LineParsed:ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat cursor))))=
   Success(mixedScanLine record)ending).
   { rewrite word_constant_value by lia;rewrite Nat2Z.id,Input;exact Parsed. }
   destruct(checker_front_line_mixed_source names levels lists graph persistent scratch fuel s(W(Z.of_nat cursor))record ending returned built handles nameHandles levelHandles st
   Size ltac:(lia)LineParsed Initial ltac:(rewrite <-Cursor;exact Call))
   as(Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & st' & Applied & After & Decls & Bytes).
   subst returned.
   assert(EndFits:Z.of_nat ending<wordModulus).
   { assert(Length:List.length input=List.length(AguaL.bytes(heap s)243))by(rewrite <-Input;apply line_input_length);lia. }
   assert(EndNonzero:W(Z.of_nat ending)<>W 0).
   { intro Equal;apply(f_equal U)in Equal;rewrite word_constant_value in Equal by lia;change(Z.of_nat ending=0)in Equal;lia. }
   assert(Advances:U(locals built 0)<U(W(Z.of_nat ending))).
   { rewrite Locals,Cursor,!word_constant_value by lia;lia. }
   pose proof(front_run_iteration_next AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"s built(W(Z.of_nat ending))Call EndNonzero Advances)as Iteration.
   rewrite Iteration in Body;injection Body as Signal Middle;subst sig middle.
   set(next:=frontRunAdvanced built(W(Z.of_nat ending)))in *.
   assert(NextInput:frontInput(heap next)=input)by(unfold next,frontRunAdvanced,frontRunCounted;cbn[heap setLoc setLocs];unfold frontInput in *;rewrite Bytes;exact Input).
   assert(NextSize:Z.of_nat(List.length(AguaL.bytes(heap next)243))+4<wordModulus)by(change(Z.of_nat(List.length(AguaL.bytes(heap built)243))+4<wordModulus);rewrite Bytes;exact Size).
   assert(NextEnough:(checkerLineRecBudget(heap next)+List.length rest+2<=Datatypes.S(Datatypes.S fuel))%nat).
   { change(checkerLineRecBudget(heap built)+List.length rest+2<=Datatypes.S(Datatypes.S fuel))%nat.
     rewrite(checker_line_budget_input(heap s)(heap built)Bytes);lia. }
   destruct(IH(Datatypes.S(Datatypes.S fuel))next signal final names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st'
   NextInput eq_refl EndFits NextSize NextEnough After Run)
   as(Signal & names'' & levels'' & lists'' & graph'' & persistent'' & scratch'' & handles'' & nameHandles'' & levelHandles'' & st'' & Fold & FinalState & FinalBytes).
   split;[exact Signal|];exists names'',levels'',lists'',graph'',persistent'',scratch'',handles'',nameHandles'',levelHandles'',st'';split;[cbn[applyMixedLines];rewrite Applied;exact Fold|].
   split;[exact FinalState|];rewrite FinalBytes;exact Bytes.
Qed.
Print Assumptions checker_front_run_mixed_loop.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontMixedRunLoop.v').write_text(HEADER+TEXT)
 print('Generated actual front_run loop to mixed name/universe/expression/header source fold.')
if __name__=='__main__':main()
