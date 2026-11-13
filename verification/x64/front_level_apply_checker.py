#!/usr/bin/env python3
"""Compose complete actual apply_level with source frontend applyLine."""
import argparse
from pathlib import Path
TEXT=r'''(** Every successful actual apply_level call implements precisely the
    selected source level-line update, retaining physical decoded ID tables. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode AguaLFrontLevelLine
  AguaCheckerSourceProgram AguaCheckerFrontDecoded AguaCheckerFrontLevelInterns AguaCheckerFrontLevelChoose AguaCheckerFrontLevelFinish.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode AguaLFrontLevelLine.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W AguaCheckerSourceProgram frontLevelChoose frontLevelFinish.
Theorem checker_apply_level_body names levels fuel state signal final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (frontLevelBody "level_fresh" "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param" "level_put") state=Ok(signal,final) ->
  signal=Returned [W 0] /\ exists levels' value decoded,
    table_bound levelValues (wordId(locals state 0))=false /\
    frontLevelRead nameValues levelValues (locals state 1) (locals state 2) (locals state 3)=Some decoded /\
    LevelViewsExtend levels levels' /\ NameLevelState names levels' (heap final) /\
    FrontNameTable (heap final) nameHandles nameValues /\
    FrontLevelTable levels' (heap final) ((wordId(locals state 0),value)::levelHandles)
      ((wordId(locals state 0),decoded)::levelValues).
Proof.
  intros State Names Levels Run;cbn [frontLevelBody step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "level_fresh" [locals state 0] state)
    as [[values after]|error] eqn:Fresh;cbn [bind] in Run;[|discriminate].
  destruct (checker_level_semantic_fresh levels fuel state (locals state 0) values after levelHandles levelValues Levels Fresh)
    as [Values [Same FreshId]].
  subst values after;cbn [setLocs hd tl] in Run;set (ready:=setLoc state 7 (W 0)) in *.
  destruct (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (frontLevelChoose "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param") ready)
    as [[r middle]|error] eqn:Choose;cbn [bind] in Run;[|discriminate].
  destruct (checker_front_level_choose names levels fuel ready r middle nameHandles nameValues levelHandles levelValues
    State Names Levels Choose) as [Signal [Frame [value [levels' [decoded [Value [Read [Views [After [NamesAfter [LevelsAfter Meaning]]]]]]]]]]].
  subst r;cbn [bind] in Run.
  destruct (checker_front_level_finish names levels' decoded fuel middle signal final nameHandles nameValues levelHandles levelValues
    After NamesAfter LevelsAfter ltac:(rewrite Value;exact Meaning) Run) as [Signal [Final [NamesFinal LevelsFinal]]].
  assert (Index:locals middle 0=locals state 0).
  { rewrite Frame by lia;reflexivity. }
  rewrite Index,Value in LevelsFinal.
  split;[exact Signal|exists levels',value,decoded].
  split;[exact FreshId|split;[exact Read|split;[exact Views|split;[exact Final|split;assumption]]]].
Qed.
Theorem checker_apply_level names levels fuel state i kind a b returned final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "apply_level" [i;kind;a;b] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ exists levels' value decoded,
    table_bound levelValues (wordId i)=false /\ frontLevelRead nameValues levelValues kind a b=Some decoded /\
    LevelViewsExtend levels levels' /\ NameLevelState names levels' (heap final) /\
    FrontNameTable (heap final) nameHandles nameValues /\
    FrontLevelTable levels' (heap final) ((wordId i,value)::levelHandles) ((wordId i,decoded)::levelValues).
Proof.
  intros State Names Levels Run.
  apply invoke_body with (fd:=exactFrontLevel "level_fresh" "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param" "level_put") in Run;
    [|exact checker_apply_level_lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (frontLevelBody "level_fresh" "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param" "level_put")
    (AguaL.State (heap state) (localsInit [i;kind;a;b]))=Ok(r,last)) in Body.
  destruct (checker_apply_level_body names levels fuel (AguaL.State (heap state) (localsInit [i;kind;a;b])) r last
    nameHandles nameValues levelHandles levelValues State Names Levels Body) as [Signal Post].
  subst r final;cbn [retVal] in Values;split;[exact Values|split;[reflexivity|exact Post]].
Qed.
Theorem checker_apply_level_source names levels fuel state i kind a b returned final nameHandles levelHandles st :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles (st_names st) -> FrontLevelTable levels (heap state) levelHandles (st_levels st) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "apply_level" [i;kind;a;b] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ exists levels' value line st',
    frontLevelLine i kind a b=Some line /\ applyLine st line=inr st' /\
    LevelViewsExtend levels levels' /\ NameLevelState names levels' (heap final) /\
    FrontNameTable (heap final) nameHandles (st_names st') /\
    FrontLevelTable levels' (heap final) ((wordId i,value)::levelHandles) (st_levels st') /\
    st_exprs st'=st_exprs st /\ st_decls st'=st_decls st.
Proof.
  intros State Names Levels Run.
  destruct (checker_apply_level names levels fuel state i kind a b returned final nameHandles (st_names st) levelHandles (st_levels st)
    State Names Levels Run) as [Result [Locals [levels' [value [decoded [Fresh [Read [Views [After [NameTable LevelTable]]]]]]]]]].
  destruct (front_level_apply st i kind a b decoded Fresh Read) as [line [Line Applied]].
  split;[exact Result|split;[exact Locals|]].
  exists levels',value,line,(mkStateD (st_names st) ((wordId i,decoded)::st_levels st) (st_exprs st) (st_decls st)).
  split;[exact Line|split;[exact Applied|split;[exact Views|split;[exact After|split;[exact NameTable|split;[exact LevelTable|split;reflexivity]]]]]].
Qed.
Print Assumptions checker_apply_level_body.
Print Assumptions checker_apply_level.
Print Assumptions checker_apply_level_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLevelApply.v').write_text(TEXT);print('Generated complete actual apply_level source correspondence.')
if __name__=='__main__':main()
