#!/usr/bin/env python3
"""Specialize the complete actual apply_str sequence to exact source applyLine."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual apply_str joins escaped POOL output, live arena preservation and
    the exact frontend name-line update, including both physical guards. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNamePoolBytes AguaLArenaNameGraphExtension AguaLArenaNameLevelState
  AguaLFrontNatIds AguaLFrontApplyStrCode AguaLFrontEscapeLoopCode AguaLFrontStrPutExecution AguaLFrontStrPutAllocation
  AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontInputSlice AguaLFrontInputList
  AguaLFrontSourceStringInterval AguaLFrontSourceScanStringReadout
  AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerFrontStringApply AguaCheckerFrontApplyNstrPool
  AguaCheckerFrontScanString AguaCheckerFrontStringSource AguaCheckerFrontStringToken AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut Scan ScanTypes.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState AguaLArenaPool AguaLArenaNamePoolBounded
  AguaLArenaNamePoolBytes AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLFrontNatIds AguaLFrontApplyStrCode
  AguaLFrontEscapeLoopCode AguaLFrontStrPutExecution AguaLFrontStrPutAllocation AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontInputSlice AguaLFrontInputList AguaLFrontSourceStringInterval AguaLFrontSourceScanStringReadout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_apply_str_definition : AguaCheckerSourceFn0041=exactApplyStr "str_put_esc" "apply_nstr".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_str_lookup : lookup AguaCheckerSourceProgram "apply_str"=Some(exactApplyStr "str_put_esc" "apply_nstr").
Proof. rewrite <-checker_apply_str_definition;vm_compute;reflexivity. Qed.
Local Opaque U W AguaCheckerSourceProgram.
Theorem checker_apply_str_body names levels fuel state signal final nameHandles levelHandles st :
  PoolOK(heap state) -> NamePoolBounded(heap state) -> NameLevelState names levels(heap state) ->
  FrontNameTable(heap state)nameHandles(st_names st) -> FrontLevelTable levels(heap state)levelHandles(st_levels st) ->
  step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(applyStrBody "str_put_esc" "apply_nstr")state=Ok(signal,final) ->
  signal=Returned[W 0] /\ exists output names' value st',
    Scan.unescape(frontRemaining(heap state)(locals state 3)(locals state 2))=Some output /\
    applyLine st(LRNameStr(wordId(locals state 0))(wordId(locals state 1))output)=inr st' /\
    NameViewsExtend names names' /\ NameLevelState names' levels(heap final) /\
    FrontNameTable(heap final)((wordId(locals state 0),value)::nameHandles)(st_names st') /\
    FrontLevelTable levels(heap final)levelHandles(st_levels st') /\
    PoolOK(heap final) /\ NamePoolBounded(heap final) /\ st_exprs st'=st_exprs st /\ st_decls st'=st_decls st.
Proof.
  intros Pool Bounds State Names Levels Run.
  cbn[applyStrBody step evalC evalCmp evalE bind]in Run.
  destruct(eqb(locals state 2)(W 0))eqn:Nonzero;cbn[step evalE bind]in Run;[discriminate|].
  cbn[evalArgs evalE bind]in Run.
  destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"[locals state 2;locals state 3]state)
    as[[pvalues ps]|error]eqn:Put;cbn[bind]in Run;[|discriminate].
  destruct(checker_str_put_source_output fuel state(locals state 2)(locals state 3)pvalues ps Pool Put)
    as[count[output[Values[Decoded[Length[Cells[AfterPool Prefix]]]]]]].
  destruct(checker_str_put_source_tables names levels fuel state(locals state 2)(locals state 3)pvalues ps
    nameHandles(st_names st)levelHandles(st_levels st)Pool Bounds State Names Levels Put)
    as[After[AfterBounds[AfterNames AfterLevels]]].
  destruct(str_put_escape_invoke AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put"
    state(locals state 2)(locals state 3)pvalues ps checker_str_put_esc_lookup checker_escape_read_contract
    checker_escape_write_contract Put)as[Locals Model].
  destruct(str_put_allocation AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put"
    state(locals state 2)(locals state 3)pvalues ps checker_str_put_esc_lookup checker_escape_read_contract
    checker_escape_write_contract Pool Put)as[count'[Values'[Frame[Top[Unsigned Room]]]]].
  rewrite Values in Values';injection Values' as Same;subst count'.
  subst pvalues;cbn[setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalCmp evalBin bind applyStrTier applyStrOffset]in Run.
  match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Guard1 end;
    cbn[bind step evalC evalE evalCmp evalBin]in Run;[discriminate|].
  match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Guard2 end;
    cbn[bind step evalArgs evalE]in Run;[discriminate|].
  cbn[setLocs setLoc locals Nat.eqb hd tl]in Run;rewrite Locals in Run.
  set(ready:=setLoc(setLoc ps 5(poolTop(heap state)))6 count)in *.
  destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nstr"
    [locals state 0;locals state 1;poolTop(heap state);count]ready)as[[values after]|error]eqn:Apply;
    cbn[bind]in Run;[|discriminate].
  destruct(checker_apply_nstr_source names levels fuel ready(locals state 0)(locals state 1)(poolTop(heap state))count
    values after nameHandles levelHandles st After AfterNames AfterLevels Apply)
    as[Result[FinalLocals[names'[value[st'[Applied[Views[FinalState[FinalNames[FinalLevels[Exprs Decls]]]]]]]]]]].
  assert(NewRange:U(poolTop(heap state))+U count<=U(poolTop(heap ready)))by(change(U(poolTop(heap state))+U count<=U(poolTop(heap ps)));rewrite Unsigned;lia).
  destruct(checker_apply_nstr_pool names levels fuel ready(locals state 0)(locals state 1)(poolTop(heap state))count
    values after nameHandles(st_names st)After AfterNames AfterPool AfterBounds NewRange Apply)as[FinalPool FinalBounds].
  cbn[step evalArgs evalE bind]in Run;injection Run as Signal Output;subst signal final.
  split;[reflexivity|exists output,names',value,st'];split;[exact Decoded|].
  change(namePoolBytes(heap ps)(poolTop(heap state))count=output)in Cells.
  cbn[ready setLoc heap]in Applied;rewrite Cells in Applied.
  repeat first[assumption|split].
Qed.
Theorem checker_apply_str_source names levels fuel state idx pre start ending returned final nameHandles levelHandles st :
  PoolOK(heap state) -> NamePoolBounded(heap state) -> NameLevelState names levels(heap state) ->
  FrontNameTable(heap state)nameHandles(st_names st) -> FrontLevelTable levels(heap state)levelHandles(st_levels st) ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_str"[idx;pre;start;ending]state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ exists output names' value st',
    Scan.unescape(frontRemaining(heap state)ending start)=Some output /\
    applyLine st(LRNameStr(wordId idx)(wordId pre)output)=inr st' /\
    NameViewsExtend names names' /\ NameLevelState names' levels(heap final) /\
    FrontNameTable(heap final)((wordId idx,value)::nameHandles)(st_names st') /\
    FrontLevelTable levels(heap final)levelHandles(st_levels st') /\
    PoolOK(heap final) /\ NamePoolBounded(heap final) /\ st_exprs st'=st_exprs st /\ st_decls st'=st_decls st.
Proof.
  intros Pool Bounds State Names Levels Run.
  apply invoke_body with(fd:=exactApplyStr "str_put_esc" "apply_nstr")in Run;[|exact checker_apply_str_lookup].
  destruct Run as[r[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
  change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(applyStrBody "str_put_esc" "apply_nstr")
    (AguaL.State(heap state)(localsInit[idx;pre;start;ending]))=Ok(r,last))in Body.
  destruct(checker_apply_str_body names levels fuel(AguaL.State(heap state)(localsInit[idx;pre;start;ending]))r last
    nameHandles levelHandles st Pool Bounds State Names Levels Body)as[Signal Post].
  subst r final;cbn[retVal]in Values;split;[exact Values|split;[reflexivity|exact Post]].
Qed.
Theorem checker_validated_string_line names levels scanFuel applyFuel state idx pre index cursor checked returned final nameHandles levelHandles st :
  PoolOK(heap state) -> NamePoolBounded(heap state) -> NameLevelState names levels(heap state) ->
  FrontNameTable(heap state)nameHandles(st_names st) -> FrontLevelTable levels(heap state)levelHandles(st_levels st) ->
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram scanFuel)"scan_string"[index]state=Ok([cursor],checked) ->
  cursor<>W 0 ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram applyFuel)"apply_str"
    [idx;pre;add index(W 1);sub cursor(W 1)]checked=Ok(returned,final) ->
  checked=state /\ returned=[W 0] /\ locals final=locals state /\ exists output names' value st',
    Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
      ScanTypes.ok output(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\ Scan.validUTF8 output=true /\
    applyLine st(LRNameStr(wordId idx)(wordId pre)output)=inr st' /\
    NameViewsExtend names names' /\ NameLevelState names' levels(heap final) /\
    FrontNameTable(heap final)((wordId idx,value)::nameHandles)(st_names st') /\
    FrontLevelTable levels(heap final)levelHandles(st_levels st') /\
    PoolOK(heap final) /\ NamePoolBounded(heap final) /\ st_exprs st'=st_exprs st /\ st_decls st'=st_decls st.
Proof.
  intros Pool Bounds State Names Levels Size ScanRun Nonzero ApplyRun.
  destruct(checker_scan_string_source scanFuel state index[cursor]checked Size ScanRun)as[Cursor Same].
  injection Cursor as Cursor;subst checked.
  destruct(source_string_interval(heap state)index cursor Size Cursor Nonzero)as[output[Parsed[Decoded[Valid Span]]]].
  destruct(checker_apply_str_source names levels applyFuel state idx pre(add index(W 1))(sub cursor(W 1))returned final
    nameHandles levelHandles st Pool Bounds State Names Levels ApplyRun)as[Returned[Locals[other[names'[value[st'[Stored Post]]]]]]].
  rewrite Decoded in Stored;injection Stored as Equal;subst other.
  split;[reflexivity|split;[exact Returned|split;[exact Locals|]]].
  exists output,names',value,st';split;[exact Parsed|split;[exact Valid|exact Post]].
Qed.
Print Assumptions checker_apply_str_source.
Print Assumptions checker_validated_string_line.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyStr.v').write_text(TEXT)
 print('Generated exact apply_str source-line correspondence.')
if __name__=='__main__':main()
