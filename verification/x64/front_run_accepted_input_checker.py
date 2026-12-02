#!/usr/bin/env python3
"""Derive complete source input history from the accepted literal frontend loop."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From Stdlib Require Import Arith.Wf_nat.
From ConLeche Require Import AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontRunCounterBound AguaLFrontAllFileInput
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLArenaMemory AguaLFrontInductiveWorkCode AguaCheckerFrontWholeAllFileViews AguaCheckerFrontBasicLoopBudget
 AguaCheckerFrontRunAcceptedLine.
Import AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontRunCounterBound AguaLFrontAllFileInput AguaLFrontTenSourceState
 AguaLFrontUtf8State AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode.
Local Opaque U W add frontRunIteration.
Theorem checker_front_run_accepted_input remaining:
 forall input cursor fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 (List.length input-cursor=remaining)%nat->
 frontInput(heap s)=input->locals s 0=W(Z.of_nat cursor)->Z.of_nat cursor<wordModulus->
 U(locals s 3)<=Z.of_nat cursor->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)+remaining+4<=fuel)%nat->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls raw)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 exec AguaCheckerSourceProgram fuel(frontRunLoop "front_line")s=Ok(signal,final)->
 (signal=Normal\/signal=Returned[W 0])->
 exists records,AllFileInputLines input cursor records/\(List.length records<=remaining)%nat.
Proof.
 induction remaining as[remaining IH]using lt_wf_ind.
 intros input cursor fuel s signal final names levels lists graph persistent scratch handles nameHandles levelHandles raw rich
 Remaining Input Cursor Fits Counter Size Enough Initial Utf8 Ready Arena Flag Small70 Small71 Run Accepted.
 destruct(Nat.lt_ge_cases cursor(List.length input))as[Inside|Outside].
 2:{ exists[];split;[apply AllFileInputDone;exact Outside|cbn;lia]. }
 assert(Length:List.length input=List.length(AguaL.bytes(heap s)243))by(rewrite <-Input;apply line_input_length).
 destruct fuel as[|[|[|[|[|fuel]]]]];try lia.
 assert(PhysicalInside:U(locals s 0)<Z.of_nat(List.length(AguaL.bytes(heap s)243))).
 { rewrite Cursor,word_constant_value by lia;lia. }
 assert(PhysicalCounter:U(locals s 3)<=U(locals s 0)).
 { rewrite Cursor,word_constant_value by lia;exact Counter. }
 destruct(checker_front_run_iteration_source(Datatypes.S(Datatypes.S fuel))s signal final Size ltac:(lia)
 PhysicalCounter PhysicalInside Run Accepted)as[record[ending Parsed]].
 rewrite Cursor,word_constant_value in Parsed by lia;rewrite Nat2Z.id,Input in Parsed.
 destruct(Nat.eq_dec ending 0)as[Zero|Nonzero].
 - subst ending;exists[record];split;[apply AllFileInputEof;assumption|cbn;lia].
 - destruct(all_file_scan_progress input cursor record ending Inside Parsed)as[Zero|Progress];[contradiction|].
   rewrite front_run_loop_unfold in Run;rewrite Cursor,!word_constant_value in Run by lia.
   assert(InBounds:(Z.of_nat cursor<?Z.of_nat(List.length(AguaL.bytes(heap s)243)))=true)by(apply Z.ltb_lt;lia).
   rewrite InBounds in Run.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
    (frontRunIteration "front_line")s)as[[sig middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(front_run_iteration_call _ _ _ _ _ _ Body)as[returned[built Call]].
   assert(LineParsed:ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat cursor))))=
    Success(allFileScanLine record)ending).
   { rewrite word_constant_value by lia;rewrite Nat2Z.id,Input;exact Parsed. }
   destruct(checker_front_line_all_file_views names levels lists graph persistent scratch fuel s(W(Z.of_nat cursor))record ending returned built handles nameHandles levelHandles raw rich
    Size ltac:(lia)LineParsed Initial Utf8 Ready Arena Flag Small70 Small71 ltac:(rewrite <-Cursor;exact Call))
    as(FlagAfter & Small70After & Small71After & Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & raw' & rich' & Applied & Utf8After & Views & After & Bytes & ReadyAfter & ArenaAfter).
   subst returned.
   assert(EndFits:Z.of_nat ending<wordModulus)by lia.
   assert(EndNonzero:W(Z.of_nat ending)<>W 0).
   { intro Equal;apply(f_equal U)in Equal;rewrite word_constant_value in Equal by lia;change(Z.of_nat ending=0)in Equal;lia. }
   assert(Advances:U(locals built 0)<U(W(Z.of_nat ending))).
   { rewrite Locals,Cursor,!word_constant_value by lia;lia. }
   pose proof(front_run_iteration_next AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))"front_line"s built(W(Z.of_nat ending))Call EndNonzero Advances)as Iteration.
   rewrite Iteration in Body;injection Body as Signal Middle;subst sig middle.
   set(next:=frontRunAdvanced built(W(Z.of_nat ending)))in *.
   assert(NextInput:frontInput(heap next)=input).
   { unfold next,frontRunAdvanced,frontRunCounted;cbn[heap setLoc setLocs];unfold frontInput in *;rewrite Bytes;exact Input. }
   assert(NextCounter:U(locals next 3)<=Z.of_nat ending).
   { pose proof(advance_counter built(W(Z.of_nat ending))ltac:(rewrite Locals;exact PhysicalCounter)Advances)as[Bound _].
     change(U(locals next 3)<=U(W(Z.of_nat ending)))in Bound.
     rewrite word_constant_value in Bound by lia;exact Bound. }
   assert(NextSize:Z.of_nat(List.length(AguaL.bytes(heap next)243))+4<wordModulus).
   { change(Z.of_nat(List.length(AguaL.bytes(heap built)243))+4<wordModulus);rewrite Bytes;exact Size. }
   assert(NextEnough:(checkerLineRecBudget(heap next)+(List.length input-ending)+4<=Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel))))%nat).
   { change(checkerLineRecBudget(heap built)+(List.length input-ending)+4<=Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel))))%nat.
     rewrite(checker_line_budget_input(heap s)(heap built)Bytes);lia. }
   destruct(IH(List.length input-ending)%nat ltac:(lia)input ending(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel))))
    next signal final names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich'
    eq_refl NextInput eq_refl EndFits NextCounter NextSize NextEnough After Utf8After ReadyAfter ArenaAfter FlagAfter Small70After Small71After Run Accepted)
    as[rest[Rest Bound]].
   exists(record::rest);split;[eapply AllFileInputNext;[exact Inside|exact Nonzero|exact Parsed|exact Rest]|cbn;lia].
Qed.
Print Assumptions checker_front_run_accepted_input.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRunAcceptedInput.v').write_text(HEADER+TEXT)
 print('Generated complete actual accepted-loop source-history extraction; not compiled.')
if __name__=='__main__':main()
