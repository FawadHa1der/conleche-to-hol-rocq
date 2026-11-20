#!/usr/bin/env python3
"""Compose computed pinned line parsing with accepted name/level arena hydration."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''(** The actual line_rec payload feeds actual apply_rec. Every parser
    child and loop is constructed, while accepted arena application is read
    from its real execution and yields the direct source frontend update. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLFrontInputList AguaLFrontLineRecInvocation
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontSourceLineResultPayload AguaLFrontSourceNameLevelLines
 AguaLFrontSourceSubEnd AguaCheckerSourceProgram AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete
 AguaCheckerFrontLineSource AguaCheckerFrontLinePayload AguaCheckerFrontSourceNameApply AguaCheckerFrontSourceLevelApply
 ScanTypes ScanCursorResult ScanFastLineLoop.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecInvocation AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontSourceLineResultPayload AguaLFrontSourceNameLevelLines AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders lineRecValue checkerLineRecBudget.
'''
def theorem(which):
 is_name=which=='name'
 cap='Name'if is_name else'Level'
 graph='names'if is_name else'levels'
 more='PoolOK(heap s)->NamePoolBounded(heap s)->'if is_name else''
 post=("NameViewsExtend names names'/\\NameLevelState names' levels(heap final)/\\\n FrontNameTable(heap final)((i,value)::nameHandles)(st_names st')/\\\n FrontLevelTable levels(heap final)levelHandles(st_levels st')"if is_name else"LevelViewsExtend levels levels'/\\NameLevelState names levels'(heap final)/\\\n FrontNameTable(heap final)nameHandles(st_names st')/\\\n FrontLevelTable levels'(heap final)((i,value)::levelHandles)(st_levels st')")
 return f'''Theorem checker_parsed_{which}_arena names levels fuel s cursor i record ending returned final nameHandles levelHandles st:
 let words:=lineRecValue checkerLineReaders(heap s)cursor in
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U cursor))true 0 0 LPAbsent=Success(ScanTypes.LR{cap} i record)ending->
 {more}NameLevelState names levels(heap s)->FrontNameTable(heap s)nameHandles(st_names st)->
 FrontLevelTable levels(heap s)levelHandles(st_levels st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"
 [nth 1 words(W 0);nth 2 words(W 0);nth 3 words(W 0);nth 4 words(W 0);nth 5 words(W 0)]s=Ok(returned,final)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(checkerLineRecBudget(heap s)))"line_rec"[cursor]s=Ok(words,s)/\\
 List.length words=6%nat/\\hd(W 0)words=W(Z.of_nat ending)/\\returned=[W 0]/\\locals final=locals s/\\exists {graph}' value st',
 applyLine st(source{cap}Line i record)=inr st'/\\{post}/\\st_exprs st'=st_exprs st/\\st_decls st'=st_decls st.
Proof.
 cbn zeta;intros Size Parsed {'Pool Bounded 'if is_name else''}State Names Levels Run.
 pose proof(checker_line_rec_payload(heap s)cursor ltac:(lia))as Payload;rewrite Parsed in Payload.
 split;[apply checker_line_rec_finite;exact Size|].
 split;[exact(proj1(checker_line_rec_result(heap s)cursor ltac:(lia)))|].
 split;[rewrite checker_line_rec_source_endpoint by lia;rewrite Parsed;reflexivity|].
 apply(checker_apply_source_{which} names levels fuel s i record
 (nth 1(lineRecValue checkerLineReaders(heap s)cursor)(W 0)) (nth 2(lineRecValue checkerLineReaders(heap s)cursor)(W 0)) (nth 3(lineRecValue checkerLineReaders(heap s)cursor)(W 0)) (nth 4(lineRecValue checkerLineReaders(heap s)cursor)(W 0)) (nth 5(lineRecValue checkerLineReaders(heap s)cursor)(W 0)) returned final nameHandles levelHandles st);
 first[exact Payload|exact Size|exact Pool|exact Bounded|exact State|exact Names|exact Levels|exact Run].
Qed.
Print Assumptions checker_parsed_{which}_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for which in ['name','level']:
  text=HEADER+theorem(which)
  if which=='level':text=text.replace('|exact Pool|exact Bounded','')
  (a.output/('AguaCheckerFrontParsed'+which.capitalize()+'Arena.v')).write_text(text)
 print('Generated computed line parser to actual name/level arena application composition.')
if __name__=='__main__':main()
