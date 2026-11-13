#!/usr/bin/env python3
"""Compose all four actual level-line branches with exact source dispatch."""
import argparse
from pathlib import Path
HEADER=r'''(** Successful actual level dispatch selects exactly one source constructor,
    with no semantic dispatch primitive and no assumed arena interpretation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode AguaLFrontLevelLine
  AguaCheckerSourceProgram AguaCheckerFrontLevelBranches.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode AguaLFrontLevelLine.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W AguaCheckerSourceProgram.
Theorem checker_front_level_choose names levels fuel state signal final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (frontLevelChoose "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param") state=Ok(signal,final) ->
  signal=Normal /\ (forall k,(k<4)%nat -> locals final k=locals state k) /\
  exists value levels' decoded,locals final 6=value /\
    frontLevelRead nameValues levelValues (locals state 1) (locals state 2) (locals state 3)=Some decoded /\
    LevelViewsExtend levels levels' /\ NameLevelState names levels' (heap final) /\
    FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
    FrontLevelMeaning levels' (heap final) value decoded.
Proof.
  intros State Names Levels Run;cbn [frontLevelChoose step evalC evalE evalCmp bind] in Run.
'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();text=HEADER
 for index,(stem,read,ctor) in enumerate([('succ','level','LSucc'),('max','level','LMax'),('imax','level','LIMax'),('param','name','LParam')],1):
  binary=index in (2,3)
  text+=f'  destruct (eqb (locals state 1) (W {index})) eqn:Tag{index}.\n  {{ change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)\n      (frontLevel'+('Binary' if binary else 'Unary')+f' "{read}_get" "intern_{stem}") state=Ok(signal,final)) in Run.\n'
  children='left right' if binary else 'child';pattern='[left [right [Value [Left [Right [Views [After [NameTable [LevelTable Meaning]]]]]]]]]' if binary else '[child [Value [Child [Views [After [NameTable [LevelTable Meaning]]]]]]]'
  text+=fr'''    destruct (checker_front_branch_{stem} names levels fuel state signal final nameHandles nameValues levelHandles levelValues
      State Names Levels Run) as [Signal [Frame [value [levels' {pattern}]]]].
    split;[exact Signal|split;[exact Frame|]].
    exists value,levels',(Syntax.{ctor} {children});split;[exact Value|split].
    - unfold frontLevelRead;rewrite {','.join('Tag'+str(x) for x in range(1,index+1))},{'Left,Right' if binary else 'Child'};reflexivity.
    - split;[exact Views|split;[exact After|split;[exact NameTable|split;assumption]]]. }}
'''
 text+='  discriminate.\nQed.\nPrint Assumptions checker_front_level_choose.\n';a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLevelChoose.v').write_text(text);print('Generated complete actual level-line dispatch proof.')
if __name__=='__main__':main()
