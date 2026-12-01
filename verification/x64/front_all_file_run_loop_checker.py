#!/usr/bin/env python3
"""Derive rich interleaved declaration-file semantics directly from the original front_run loop."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontAllFileInput
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode
 AguaCheckerFrontWholeAllFile AguaCheckerFrontBasicLoopBudget.
Import AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontAllFileInput AguaLFrontTenSourceState
 AguaLFrontUtf8State AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode.
Local Opaque U W add frontRunIteration.
Theorem checker_front_run_all_file_loop input cursor records:
 AllFileInputLines input cursor records->
 forall fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 frontInput(heap s)=input->locals s 0=W(Z.of_nat cursor)->Z.of_nat cursor<wordModulus->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)+List.length records+4<=fuel)%nat->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls raw)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 exec AguaCheckerSourceProgram fuel(frontRunLoop "front_line")s=Ok(signal,final)->
 (signal=Normal\/signal=Returned[W 0])/\exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 applyAllFileLines rich records=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw')/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intro Parsed;induction Parsed as[cursor Done|cursor record Inside Parsed|cursor record ending rest Inside Nonzero Parsed Tail IH];
 intros fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles raw rich Input Cursor Fits Size Enough Initial Utf8 Ready Arena Flag Small70 Small71 Run.
 - destruct fuel as[|fuel];[discriminate|].
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(Outside:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=false).
   { apply Z.ltb_ge;rewrite <-line_input_length,Input;lia. }
   rewrite Outside in Run;injection Run as Signal Final;subst signal final.
   split;[left;reflexivity|];exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,rich.
   split;[reflexivity|split;[exact Utf8|split;[exact Initial|split;[exact Ready|split;[exact Arena|exact(conj Flag(conj Small70(conj Small71 eq_refl)))]]]]].
 - destruct fuel as[|[|[|[|[|fuel]]]]];cbn[List.length]in Enough;try lia.
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(InBounds:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=true).
   { apply Z.ltb_lt;rewrite <-line_input_length,Input;lia. }
   rewrite InBounds in Run.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
   (frontRunIteration "front_line")s)as[[sig middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(front_run_iteration_call _ _ _ _ _ _ Body)as[returned[built Call]].
   assert(LineParsed:ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat cursor))))=
   Success(allFileScanLine record)0).
   { rewrite word_constant_value by lia;rewrite Nat2Z.id,Input;exact Parsed. }
   destruct(checker_front_line_all_file names levels lists graph persistent scratch fuel s(W(Z.of_nat cursor))record 0 returned built handles nameHandles levelHandles raw rich
   Size ltac:(lia)LineParsed Initial Utf8 Ready Arena Flag Small70 Small71 ltac:(rewrite <-Cursor;exact Call))
   as(FlagAfter & Small70After & Small71After & Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & raw' & rich' & Applied & Utf8After & After & Bytes & ReadyAfter & ArenaAfter).
   subst returned.
   pose proof(front_run_iteration_eof AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))"front_line"s built Call)as Iteration.
   rewrite Iteration in Body;injection Body as Signal Middle;subst sig middle;injection Run as Signal Final;subst signal final.
   split;[right;reflexivity|];exists names',levels',lists',graph',persistent',scratch',handles',nameHandles',levelHandles',raw',rich'.
   split;[cbn[applyAllFileLines];rewrite Applied;reflexivity|].
   exact(conj Utf8After(conj After(conj ReadyAfter(conj ArenaAfter(conj FlagAfter(conj Small70After(conj Small71After Bytes))))))).
 - destruct(all_file_scan_progress input cursor record ending Inside Parsed)as[Zero|Progress];[contradiction|].
   destruct fuel as[|[|[|[|[|fuel]]]]];cbn[List.length]in Enough;try lia.
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(InBounds:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=true).
   { apply Z.ltb_lt;rewrite <-line_input_length,Input;lia. }
   rewrite InBounds in Run.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
   (frontRunIteration "front_line")s)as[[sig middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(front_run_iteration_call _ _ _ _ _ _ Body)as[returned[built Call]].
   assert(LineParsed:ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat cursor))))=
   Success(allFileScanLine record)ending).
   { rewrite word_constant_value by lia;rewrite Nat2Z.id,Input;exact Parsed. }
   destruct(checker_front_line_all_file names levels lists graph persistent scratch fuel s(W(Z.of_nat cursor))record ending returned built handles nameHandles levelHandles raw rich
   Size ltac:(lia)LineParsed Initial Utf8 Ready Arena Flag Small70 Small71 ltac:(rewrite <-Cursor;exact Call))
   as(FlagAfter & Small70After & Small71After & Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & raw' & rich' & Applied & Utf8After & After & Bytes & ReadyAfter & ArenaAfter).
   subst returned.
   assert(EndFits:Z.of_nat ending<wordModulus).
   { assert(Length:List.length input=List.length(AguaL.bytes(heap s)243))by(rewrite <-Input;apply line_input_length);lia. }
   assert(EndNonzero:W(Z.of_nat ending)<>W 0).
   { intro Equal;apply(f_equal U)in Equal;rewrite word_constant_value in Equal by lia;change(Z.of_nat ending=0)in Equal;lia. }
   assert(Advances:U(locals built 0)<U(W(Z.of_nat ending))).
   { rewrite Locals,Cursor,!word_constant_value by lia;lia. }
   pose proof(front_run_iteration_next AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))"front_line"s built(W(Z.of_nat ending))Call EndNonzero Advances)as Iteration.
   rewrite Iteration in Body;injection Body as Signal Middle;subst sig middle.
   set(next:=frontRunAdvanced built(W(Z.of_nat ending)))in *.
   assert(NextInput:frontInput(heap next)=input)by(unfold next,frontRunAdvanced,frontRunCounted;cbn[heap setLoc setLocs];unfold frontInput in *;rewrite Bytes;exact Input).
   assert(NextSize:Z.of_nat(List.length(AguaL.bytes(heap next)243))+4<wordModulus)by(change(Z.of_nat(List.length(AguaL.bytes(heap built)243))+4<wordModulus);rewrite Bytes;exact Size).
   assert(NextEnough:(checkerLineRecBudget(heap next)+List.length rest+4<=Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel))))%nat).
   { change(checkerLineRecBudget(heap built)+List.length rest+4<=Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel))))%nat.
     rewrite(checker_line_budget_input(heap s)(heap built)Bytes);lia. }
   destruct(IH(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel))))next signal final names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich'
   NextInput eq_refl EndFits NextSize NextEnough After Utf8After ReadyAfter ArenaAfter FlagAfter Small70After Small71After Run)
   as(Signal & names'' & levels'' & lists'' & graph'' & persistent'' & scratch'' & handles'' & nameHandles'' & levelHandles'' & raw'' & rich'' & Fold & Utf8Final & FinalState & ReadyFinal & ArenaFinal & FlagFinal & Small70Final & Small71Final & FinalBytes).
   split;[exact Signal|];exists names'',levels'',lists'',graph'',persistent'',scratch'',handles'',nameHandles'',levelHandles'',raw'',rich''.
   split;[cbn[applyAllFileLines];rewrite Applied;exact Fold|].
   split;[exact Utf8Final|split;[exact FinalState|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]].
   rewrite FinalBytes;exact Bytes.
Qed.
Print Assumptions checker_front_run_all_file_loop.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontAllFileRunLoop.v').write_text(HEADER+TEXT)
 print('Generated actual front_run loop with exact rich file fold and full physical declaration retention.')
if __name__=='__main__':main()
