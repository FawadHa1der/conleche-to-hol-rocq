#!/usr/bin/env python3
"""Link actual apply_nstr execution to the exact source frontend line update."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual string-name line application: all parser-table calls, physical
    interning and the fixed-width result guard compose to exact applyLine. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState
  AguaLArenaNamePoolBytes AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLArenaNameStores
  AguaLFrontNatIds AguaLFrontStringCode AguaLFrontStringTables AguaLFrontLevelTableFrame
  AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerFrontDecoded AguaCheckerFrontTableFrames
  AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaNamePoolBytes AguaLArenaNameGraphExtension AguaLArenaNameLevelState
  AguaLArenaNameStores AguaLFrontNatIds AguaLFrontStringCode AguaLFrontStringTables AguaLFrontLevelTableFrame
  AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_apply_nstr_definition : AguaCheckerSourceFn0039=
  exactFrontString "name_get" "name_fresh" "intern_nstr" "name_put".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_nstr_lookup : lookup AguaCheckerSourceProgram "apply_nstr"=
  Some(exactFrontString "name_get" "name_fresh" "intern_nstr" "name_put").
Proof. rewrite <-checker_apply_nstr_definition;vm_compute;reflexivity. Qed.
Local Opaque U W AguaCheckerSourceProgram.
Theorem checker_apply_nstr_body names levels fuel state signal final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (frontStringBody "name_get" "name_fresh" "intern_nstr" "name_put") state=Ok(signal,final) ->
  signal=Returned [W 0] /\ exists names' value parent,
    table_bound nameValues (wordId(locals state 0))=false /\
    table_get nameValues (wordId(locals state 1))=Some parent /\
    NameViewsExtend names names' /\ NameLevelState names' levels (heap final) /\
    FrontNameTable (heap final) ((wordId(locals state 0),value)::nameHandles)
      ((wordId(locals state 0),Syntax.NStr parent (namePoolBytes (heap state) (locals state 2) (locals state 3)))::nameValues) /\
    FrontLevelTable levels (heap final) levelHandles levelValues.
Proof.
  intros Initial NameTable LevelTable Run.
  cbn [frontStringBody step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "name_get" [locals state 1] state)
    as [[qvalues qs]|error] eqn:Get;cbn [bind] in Run;[|discriminate].
  destruct (checker_name_semantic_get fuel state (locals state 1) qvalues qs nameHandles nameValues NameTable Get)
    as [Same [q [parent [QV [QFits [Parent ParentMeaning]]]]]].
  subst qs qvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (freshReady:=setLoc state 4 q) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "name_fresh" [locals state 0] freshReady)
    as [[fvalues fs]|error] eqn:Fresh;cbn [bind] in Run;[|discriminate].
  destruct (checker_name_semantic_fresh fuel freshReady (locals state 0) fvalues fs nameHandles nameValues NameTable Fresh)
    as [FV [Same FreshId]].
  subst fs fvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (internReady:=setLoc freshReady 5 (W 0)) in *.
  cbn [freshReady setLoc locals Nat.eqb] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nstr" [q;locals state 2;locals state 3] internReady)
    as [[ivalues ims]|error] eqn:Intern;cbn [bind] in Run;[|discriminate].
  destruct (front_string_tables names levels parent AguaCheckerSourceProgram fuel "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
    (W 67108864) (W 2214592512) internReady q (locals state 2) (locals state 3) ivalues ims nameHandles nameValues levelHandles levelValues
    Initial ParentMeaning NameTable LevelTable ltac:(split;reflexivity) checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup checker_nstr_find_lookup checker_nstr_push_lookup
    checker_intern_nstr_lookup Intern) as [ILocals [value [names' [IV [Views [AfterIntern [NamesAfter [LevelsAfter Meaning]]]]]]]].
  subst ivalues;cbn [setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalArgs evalCmp bind] in Run.
  destruct (U (W 4294967296) <=? U value)%Z eqn:Bound;cbn [step evalE bind] in Run;[discriminate|].
  apply Z.leb_gt in Bound;change (U value<4294967296) in Bound.
  cbn [setLoc locals Nat.eqb] in Run.
  rewrite ILocals in Run;cbn [internReady freshReady setLoc locals Nat.eqb hd tl] in Run.
  set (putReady:=setLoc ims 6 value) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "name_put" [locals state 0;value] putReady)
    as [[pvalues ps]|error] eqn:Put;cbn [bind] in Run;[|discriminate].
  destruct (checker_name_semantic_put names' levels fuel putReady (locals state 0) value
    (Syntax.NStr parent (namePoolBytes (heap state) (locals state 2) (locals state 3))) pvalues ps nameHandles nameValues
    AfterIntern NamesAfter Meaning Bound Put) as [PV [_ [AfterPut NamesFinal]]].
  destruct (checker_name_id_other_table_frame "name_put" fuel [locals state 0;value] putReady pvalues ps
    ltac:(cbn [checker_name_id_names In];tauto) Put) as [_ LevelFrame].
  assert (LevelsFinal:FrontLevelTable levels (heap ps) levelHandles levelValues).
  { exact (front_level_table_names_frame names' names' levels (heap putReady) (heap ps) levelHandles levelValues
      (state_names _ _ _ AfterIntern) (state_names _ _ _ AfterPut) (fun h node V=>V)
      (state_levels _ _ _ AfterPut) LevelFrame LevelsAfter). }
  injection Run as Signal Output;subst signal final;split;[reflexivity|].
  exists names',value,parent;split;[exact FreshId|split;[exact Parent|split;[exact Views|split;[exact AfterPut|split;assumption]]]].
Qed.
Theorem checker_apply_nstr names levels fuel state i pre o l returned final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "apply_nstr" [i;pre;o;l] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ exists names' value parent,
    table_bound nameValues (wordId i)=false /\ table_get nameValues (wordId pre)=Some parent /\
    NameViewsExtend names names' /\ NameLevelState names' levels (heap final) /\
    FrontNameTable (heap final) ((wordId i,value)::nameHandles)
      ((wordId i,Syntax.NStr parent (namePoolBytes (heap state) o l))::nameValues) /\
    FrontLevelTable levels (heap final) levelHandles levelValues.
Proof.
  intros State Names Levels Run.
  apply invoke_body with (fd:=exactFrontString "name_get" "name_fresh" "intern_nstr" "name_put") in Run;
    [|exact checker_apply_nstr_lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (frontStringBody "name_get" "name_fresh" "intern_nstr" "name_put")
    (AguaL.State (heap state) (localsInit [i;pre;o;l]))=Ok(r,last)) in Body.
  destruct (checker_apply_nstr_body names levels fuel (AguaL.State (heap state) (localsInit [i;pre;o;l])) r last
    nameHandles nameValues levelHandles levelValues State Names Levels Body) as [Signal Post].
  subst r final;cbn [retVal] in Values;split;[exact Values|split;[reflexivity|exact Post]].
Qed.
Theorem checker_apply_nstr_source names levels fuel state i pre o l returned final nameHandles levelHandles st :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles (st_names st) -> FrontLevelTable levels (heap state) levelHandles (st_levels st) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "apply_nstr" [i;pre;o;l] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ exists names' value st',
    applyLine st (LRNameStr (wordId i) (wordId pre) (namePoolBytes (heap state) o l))=inr st' /\
    NameViewsExtend names names' /\ NameLevelState names' levels (heap final) /\
    FrontNameTable (heap final) ((wordId i,value)::nameHandles) (st_names st') /\
    FrontLevelTable levels (heap final) levelHandles (st_levels st') /\
    st_exprs st'=st_exprs st /\ st_decls st'=st_decls st.
Proof.
  intros State Names Levels Run.
  destruct (checker_apply_nstr names levels fuel state i pre o l returned final nameHandles (st_names st) levelHandles (st_levels st)
    State Names Levels Run) as [Result [Locals [names' [value [parent [Fresh [Parent [Views [After [NameTable LevelTable]]]]]]]]]].
  split;[exact Result|split;[exact Locals|]].
  exists names',value,(mkStateD ((wordId i,Syntax.NStr parent (namePoolBytes (heap state) o l))::st_names st) (st_levels st) (st_exprs st) (st_decls st)).
  split;[cbn [applyLine];rewrite Fresh,Parent;reflexivity|].
  split;[exact Views|split;[exact After|split;[exact NameTable|split;[exact LevelTable|split;reflexivity]]]].
Qed.
Print Assumptions checker_apply_nstr_lookup.
Print Assumptions checker_apply_nstr_body.
Print Assumptions checker_apply_nstr.
Print Assumptions checker_apply_nstr_source.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    if functions[39][0] != 'apply_nstr':
        raise ValueError('source function index changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontStringApply.v').write_text(TEXT)
    print('Generated exact string-name frontend line correspondence.')


if __name__ == '__main__':
    main()
