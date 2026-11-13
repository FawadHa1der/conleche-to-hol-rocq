#!/usr/bin/env python3
"""Prove the actual level-line guard and final table update."""
import argparse
from pathlib import Path
TEXT=r'''(** Actual level-line completion checks the handle bound and performs the
    complete potentially growing level setter while preserving the name map. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode AguaLFrontNameTableFrame
  AguaCheckerSourceProgram AguaCheckerFrontDecoded AguaCheckerFrontTableFrames.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLFrontNatIds AguaLFrontLevelMeaning
  AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode AguaLFrontNameTableFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W AguaCheckerSourceProgram.
Theorem checker_front_level_finish names levels decoded fuel state signal final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  FrontLevelMeaning levels (heap state) (locals state 6) decoded ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) (frontLevelFinish "level_put") state=Ok(signal,final) ->
  signal=Returned [W 0] /\ NameLevelState names levels (heap final) /\
    FrontNameTable (heap final) nameHandles nameValues /\
    FrontLevelTable levels (heap final) ((wordId(locals state 0),locals state 6)::levelHandles)
      ((wordId(locals state 0),decoded)::levelValues).
Proof.
  intros State Names Levels Meaning Run;cbn [frontLevelFinish step evalC evalE evalArgs evalCmp bind] in Run.
  destruct (U (W 4294967296) <=? U (locals state 6))%Z eqn:Bound;cbn [step evalE bind] in Run;[discriminate|].
  apply Z.leb_gt in Bound;change (U(locals state 6)<4294967296) in Bound.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "level_put" [locals state 0;locals state 6] state)
    as [[values after]|error] eqn:Put;cbn [bind] in Run;[|discriminate].
  destruct (checker_level_semantic_put names levels fuel state (locals state 0) (locals state 6) decoded values after levelHandles levelValues
    State Levels Meaning Bound Put) as [Values [_ [After LevelAfter]]].
  destruct (checker_level_id_other_table_frame "level_put" fuel [locals state 0;locals state 6] state values after
    ltac:(cbn [checker_level_id_names In];tauto) Put) as [_ NameFrame].
  assert (NameAfter:FrontNameTable (heap after) nameHandles nameValues).
  { exact (front_name_table_frame names names (heap state) (heap after) nameHandles nameValues
      (state_names _ _ _ State) (state_names _ _ _ After) (fun h node Read=>Read) NameFrame Names). }
  injection Run as Signal Output;subst signal final;split;[reflexivity|split;[exact After|split;assumption]].
Qed.
Print Assumptions checker_front_level_finish.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLevelFinish.v').write_text(TEXT);print('Generated actual level-line guard and setter proof.')
if __name__=='__main__':main()
