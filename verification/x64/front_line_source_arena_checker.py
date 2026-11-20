#!/usr/bin/env python3
"""Compose accepted actual whole front_line calls with direct source arena updates."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontSourceLineResultPayload AguaLFrontSourceNameLevelLines
 AguaLFrontSourceLineForward AguaLFrontSourceLinePhysical AguaLFrontSourceLineObject AguaLFrontSourceLineDispatchRun
 AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun AguaLFrontSourceSubEnd AguaLFrontLineRecInvocation
 AguaCheckerSourceProgram AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete
 AguaCheckerFrontLineSource AguaCheckerFrontLinePayload AguaCheckerFrontLineDriver
 AguaCheckerFrontSourceNameApply AguaCheckerFrontSourceLevelApply
 ScanTypes ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontSourceLineResultPayload AguaLFrontSourceNameLevelLines AguaLFrontSourceLineForward AguaLFrontSourceLinePhysical
 AguaLFrontSourceLineObject AguaLFrontSourceLineDispatchRun AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun
 AguaLFrontSourceSubEnd AguaLFrontLineRecInvocation ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders lineRecValue checkerLineRecBudget.
'''
SOURCE=r'''Theorem checker_front_line_source_object fuel index s value ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U index))=Success value ending->value<>LRBlank->
 let start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U index))))in
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[index]s=
 frontLineReturn(W(Z.of_nat ending))
 (frontLineSelected AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_dline" "apply_rec" "apply_expr"
 start(lineRecValue checkerLineReaders(heap s)(add start(W 1)))s).
Proof.
 intros Size Enough Parsed Nonblank;cbn zeta;rewrite checker_front_line_run by assumption.
 apply front_line_source_object with(value:=value);[lia| |exact Parsed|exact Nonblank].
 intro cursor;split;[exact(proj1(checker_line_rec_result(heap s)cursor ltac:(lia)))|].
 apply checker_line_rec_source_endpoint;lia.
Qed.
Theorem checker_front_line_source_payload m index value ending:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanFastLineNatural.scanLineFwd(frontInput m)(Z.to_nat(U index))=Success value ending->value<>LRBlank->
 let start:=W(Z.of_nat(ScanCursor.skipWs(frontInput m)(Z.to_nat(U index))))in
 let words:=lineRecValue checkerLineReaders m(add start(W 1))in
 LineOutputWords m value(nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0)).
Proof.
 intros Size Parsed Nonblank;cbn zeta.
 destruct(line_forward_source _ _ _ _ Parsed Nonblank)as[Inside[Brace[inner[Object[Bounds End]]]]].
 set(start:=ScanCursor.skipWs(frontInput m)(Z.to_nat(U index)))in *.
 pose proof(line_input_length m)as Length.
 pose proof(checker_line_rec_payload m(add(W(Z.of_nat start))(W 1))ltac:(lia))as Payload.
 assert(Cursor:Z.to_nat(U(add(W(Z.of_nat start))(W 1)))=(start+1)%nat).
 { rewrite line_natural_next,word_constant_value by lia;apply Nat2Z.id. }
 rewrite Cursor,Object in Payload;exact Payload.
Qed.
Print Assumptions checker_front_line_source_object.
Print Assumptions checker_front_line_source_payload.
'''
def theorem(which):
 is_name=which=='name'
 cap='Name'if is_name else'Level'
 graph='names'if is_name else'levels'
 more='PoolOK(heap s)->NamePoolBounded(heap s)->'if is_name else''
 post=("NameViewsExtend names names'/\\NameLevelState names' levels(heap final)/\\\n FrontNameTable(heap final)((i,value)::nameHandles)(st_names st')/\\\n FrontLevelTable levels(heap final)levelHandles(st_levels st')"if is_name else"LevelViewsExtend levels levels'/\\NameLevelState names levels'(heap final)/\\\n FrontNameTable(heap final)nameHandles(st_names st')/\\\n FrontLevelTable levels'(heap final)((i,value)::levelHandles)(st_levels st')")
 return f'''Theorem checker_front_line_{which}_arena names levels fuel s cursor i record ending returned final nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(ScanTypes.LR{cap} i record)ending->
 {more}NameLevelState names levels(heap s)->FrontNameTable(heap s)nameHandles(st_names st)->
 FrontLevelTable levels(heap s)levelHandles(st_levels st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\\locals final=locals s/\\exists {graph}' value st',
 applyLine st(source{cap}Line i record)=inr st'/\\{post}/\\st_exprs st'=st_exprs st/\\st_decls st'=st_decls st.
Proof.
 intros Size Enough Parsed {'Pool Bounded 'if is_name else''}State Names Levels Run.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_record in Run by
 (exact(source_{which}_tag(heap s)i record (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 split;[exact Return|].
 destruct(checker_apply_source_{which} names levels fuel s i record
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final nameHandles levelHandles st Payload {'Size Pool Bounded 'if is_name else''}State Names Levels Applied)
 as[Values Post];exact Post.
Qed.
Print Assumptions checker_front_line_{which}_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontWholeSource.v').write_text(HEADER+SOURCE)
 for which in ['name','level']:
  (a.output/('AguaCheckerFrontWhole'+which.capitalize()+'Arena.v')).write_text(HEADER+'From ConLeche Require Import AguaCheckerFrontWholeSource.\n'+theorem(which))
 print('Generated whole front_line source/name/level arena acceptance composition.')
if __name__=='__main__':main()
