#!/usr/bin/env python3
"""Discharge logical lookup contracts for the seven real pair-key find functions."""
import argparse
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source program changed')
    text = '''(** Original exact-table calls refine their two-field logical maps. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaPairFields AguaCheckerSourceProgram AguaCheckerKeyedFind.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaPairFields.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checker_pair_hash a b := mul (evalBin BXor (checker_unary_hash a) b) (W 1099511628211).
'''
    for name, constructor, access in [('app_find', 'CApp', 'packed'), ('const_find', 'CConst', 'packed'),
        ('fvar_find', 'CFVar', 'separate'), ('forall_find', 'CForall', 'packed'), ('imax_find', 'CIMax', 'packed'),
        ('lam_find', 'CLam', 'packed'), ('max_find', 'CMax', 'packed')]:
        text += fr'''Theorem checker_{name}_pair_logical D fuel state tier tb a b values final :
  U a<4294967296 -> U b<4294967296 ->
  PairTier D (constructorKind {constructor}) (constructorSchema {constructor})
    ({access}FieldLow (constructorSchema {constructor})) ({access}FieldHigh (constructorSchema {constructor}))
    checker_pair_hash (heap state) tier tb ->
  TierLayout (constructorSchema {constructor}) (heap state) tier ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [tier;a;b;checker_pair_hash a b] state=Ok (values,final) ->
  final=state /\ PairFindResult D (constructorKind {constructor}) (constructorSchema {constructor}) tier tb (a,b) values.
Proof.
  intros A B; exact (pair_find_correct D (constructorKind {constructor}) (constructorSchema {constructor})
    ({access}FieldLow (constructorSchema {constructor})) ({access}FieldHigh (constructorSchema {constructor})) checker_pair_hash
    a b AguaCheckerSourceProgram "{name}" fuel state tier tb values final A B checker_{name}_keyed_lookup).
Qed.
Print Assumptions checker_{name}_pair_logical.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerPairFind.v').write_text(text)
    print('Generated seven complete logical pair-key find refinements.')


if __name__ == '__main__':
    main()
