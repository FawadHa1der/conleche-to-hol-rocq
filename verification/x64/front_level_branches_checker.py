#!/usr/bin/env python3
"""Prove all actual level-line lookup/constructor branch executions."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
HEADER = r'''(** Actual four level-line branches preserve source tables and return
    the correctly decoded constructor, with exact untouched caller arguments. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode
  AguaCheckerSourceProgram AguaCheckerFrontDecoded AguaCheckerFrontLevelInterns.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNatIds AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W AguaCheckerSourceProgram.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    text=HEADER
    for stem,read,ctor in [('succ','level','LSucc'),('param','name','LParam')]:
        getargs='levels ' if read=='level' else ''
        table='LevelTable' if read=='level' else 'NameTable'
        handles='levelHandles' if read=='level' else 'nameHandles'
        values='levelValues' if read=='level' else 'nameValues'
        text+=fr'''Theorem checker_front_branch_{stem} names levels fuel state signal final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) (frontLevelUnary "{read}_get" "intern_{stem}") state=Ok(signal,final) ->
  signal=Normal /\ (forall k,(k<4)%nat -> locals final k=locals state k) /\
  exists value levels' child,locals final 6=value /\ table_get {values} (wordId(locals state 2))=Some child /\
    LevelViewsExtend levels levels' /\ NameLevelState names levels' (heap final) /\
    FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
    FrontLevelMeaning levels' (heap final) value (Syntax.{ctor} child).
Proof.
  intros Initial NameTable LevelTable Run;cbn [frontLevelUnary step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{read}_get" [locals state 2] state)
    as [[qvalues qs]|error] eqn:Get;cbn [bind] in Run;[|discriminate].
  destruct (checker_{read}_semantic_get {getargs}fuel state (locals state 2) qvalues qs {handles} {values} {table} Get)
    as [Same [q [child [QV [Fits [Child Meaning]]]]]].
  subst qs qvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (ready:=setLoc state 4 q) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{stem}" [q] ready)
    as [[ivalues ims]|error] eqn:Intern;cbn [bind] in Run;[|discriminate].
  destruct (checker_front_intern_{stem} names levels fuel ready q child ivalues ims nameHandles nameValues levelHandles levelValues
    Initial Meaning NameTable LevelTable Intern)
    as [Locals [value [levels' [Values [Views [State [Names [Levels Output]]]]]]]].
  subst ivalues;injection Run as Signal Final;subst signal final;split;[reflexivity|split].
  - intros k Small;cbn [setLocs setLoc locals hd tl];rewrite Locals;cbn [ready setLoc locals].
    assert (K6:Nat.eqb k 6=false) by (apply Nat.eqb_neq;lia).
    assert (K4:Nat.eqb k 4=false) by (apply Nat.eqb_neq;lia).
    rewrite K6,K4;reflexivity.
  - exists value,levels',child;split;[reflexivity|split;[exact Child|split;[exact Views|split;[exact State|split;[exact Names|split;assumption]]]]].
Qed.
Print Assumptions checker_front_branch_{stem}.
'''
    for stem,ctor in [('max','LMax'),('imax','LIMax')]:
        text+=fr'''Theorem checker_front_branch_{stem} names levels fuel state signal final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) (frontLevelBinary "level_get" "intern_{stem}") state=Ok(signal,final) ->
  signal=Normal /\ (forall k,(k<4)%nat -> locals final k=locals state k) /\
  exists value levels' left right,locals final 6=value /\
    table_get levelValues (wordId(locals state 2))=Some left /\ table_get levelValues (wordId(locals state 3))=Some right /\
    LevelViewsExtend levels levels' /\ NameLevelState names levels' (heap final) /\
    FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
    FrontLevelMeaning levels' (heap final) value (Syntax.{ctor} left right).
Proof.
  intros Initial NameTable LevelTable Run;cbn [frontLevelBinary step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "level_get" [locals state 2] state)
    as [[qvalues qs]|error] eqn:GetA;cbn [bind] in Run;[|discriminate].
  destruct (checker_level_semantic_get levels fuel state (locals state 2) qvalues qs levelHandles levelValues LevelTable GetA)
    as [Same [a [left [QV [AFits [Left MeaningA]]]]]].
  subst qs qvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (secondReady:=setLoc state 4 a) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "level_get" [locals state 3] secondReady)
    as [[bvalues bs]|error] eqn:GetB;cbn [bind] in Run;[|discriminate].
  destruct (checker_level_semantic_get levels fuel secondReady (locals state 3) bvalues bs levelHandles levelValues LevelTable GetB)
    as [Same [b [right [BV [BFits [Right MeaningB]]]]]].
  subst bs bvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (ready:=setLoc secondReady 5 b) in *;cbn [secondReady setLoc locals Nat.eqb] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{stem}" [a;b] ready)
    as [[ivalues ims]|error] eqn:Intern;cbn [bind] in Run;[|discriminate].
  destruct (checker_front_intern_{stem} names levels fuel ready a b left right ivalues ims nameHandles nameValues levelHandles levelValues
    Initial MeaningA MeaningB NameTable LevelTable Intern)
    as [Locals [value [levels' [Values [Views [State [Names [Levels Output]]]]]]]].
  subst ivalues;injection Run as Signal Final;subst signal final;split;[reflexivity|split].
  - intros k Small;cbn [setLocs setLoc locals hd tl];rewrite Locals;cbn [ready secondReady setLoc locals].
    assert (K6:Nat.eqb k 6=false) by (apply Nat.eqb_neq;lia).
    assert (K5:Nat.eqb k 5=false) by (apply Nat.eqb_neq;lia).
    assert (K4:Nat.eqb k 4=false) by (apply Nat.eqb_neq;lia).
    rewrite K6,K5,K4;reflexivity.
  - exists value,levels',left,right;split;[reflexivity|split;[exact Left|split;[exact Right|split;[exact Views|split;[exact State|split;[exact Names|split;assumption]]]]]].
Qed.
Print Assumptions checker_front_branch_{stem}.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontLevelBranches.v').write_text(text)
    print('Generated all actual level-line branch proofs.')

if __name__=='__main__':main()
