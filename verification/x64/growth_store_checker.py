#!/usr/bin/env python3
"""Specialize full logical store preservation to all nineteen literal growth branches.

The input branch equations and execution facts have already been independently
checked against the pinned staged source. Pooled node interpretations remain
explicit pure parameters until the full recursive arena interpretation is built.
"""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import INSTANCES, ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    exact0 = {'CZero', 'CAnon'}
    exact1 = {'CBVar', 'CParam', 'CSort', 'CSucc'}
    exact2 = {'CApp', 'CConst', 'CFVar', 'CForall', 'CIMax', 'CLam', 'CMax'}
    text = '''(** Actual nineteen source growth branches preserve their full logical stores.
  Exact record instances discharge all contracts. Fingerprint stores use the
  actual finite field hashes and a pure pooled-node interpretation parameter;
  the global recursive arena interpretation is a separate remaining obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaRelation AguaLArenaPackKey AguaLArenaRecordView
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairContracts AguaLArenaPairFields
  AguaLArenaPooledGrowth AguaLArenaGrowHash AguaLArenaGrowthInstances AguaLArenaPairGrowth AguaLArenaGrowthSource
  AguaCheckerSourceProgram AguaCheckerGrowClear AguaCheckerWholeGrowth.
Import X64Words X64CompilerBin AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaRelation
  AguaLArenaPackKey AguaLArenaRecordView AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairContracts
  AguaLArenaPairFields AguaLArenaPooledGrowth AguaLArenaGrowHash AguaLArenaGrowthInstances AguaLArenaPairGrowth AguaLArenaGrowthSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W add mul sub.
Definition checker_growth_fnv3 a b c := mul (evalBin BXor (fnvPair a b) c) fnvPrime.
'''
    for name, constructor in INSTANCES:
        schema = f'(constructorSchema {constructor})'
        kind = f'(constructorKind {constructor})'
        if constructor in exact0:
            params = 'A D'
            store = f'NullaryStore A D {kind} {schema}'
            invoke = f'nullary_growth_store A D {kind} {schema} (heap s) (heap t) on persistent scratch (locals s 0)'
            obligations = f'(constructor_schema_wf {constructor}) Tier Rel Model'
        elif constructor in exact1:
            params = 'D'
            store = f'WordStore D {kind} {schema} fnvWord'
            invoke = f'word_growth_store D {kind} {schema} (heap s) (heap t) on persistent scratch (locals s 0)'
            obligations = f'(constructor_schema_wf {constructor}) eq_refl Tier Rel Model'
        elif constructor in exact2:
            params = 'D'
            access = 'separate' if constructor == 'CFVar' else 'packed'
            store = f'PairStore D {kind} {schema} ({access}FieldLow {schema}) ({access}FieldHigh {schema}) fnvPair'
            invoke = f'{access}_growth_store D {kind} {schema} (heap s) (heap t) on persistent scratch (locals s 0)'
            obligations = f'(constructor_schema_wf {constructor}) Tier ltac:(reflexivity) Rel Model'
        else:
            params = 'A D eq interpret'
            nth = lambda n: f'(List.nth {n} fields (W 0))'
            fld = lambda n: f'(field {schema} m tier i (W {n}))'
            if constructor in {'CLit', 'CStr', 'CLevels'}:
                index = 2 if constructor == 'CLevels' else 3
                hdef, observed = nth(index), fld(index)
            elif constructor == 'CNum':
                hdef, observed = f'fnvPair {nth(0)} {nth(1)}', f'fnvPair {fld(0)} {fld(1)}'
            elif constructor == 'CLet':
                hdef = f'checker_growth_fnv3 (keyLow {nth(0)}) (keyHigh {nth(0)}) {nth(1)}'
                observed = f'checker_growth_fnv3 (keyLow {fld(0)}) (keyHigh {fld(0)}) {fld(1)}'
            elif constructor == 'CProj':
                hdef = f'checker_growth_fnv3 (keyLow {nth(0)}) {nth(1)} (keyHigh {nth(0)})'
                observed = f'checker_growth_fnv3 (keyLow {fld(0)}) {fld(1)} (keyHigh {fld(0)})'
            else:
                raise ValueError(constructor)
            text += f'''Definition checker_{name}_record_hash (fields:list word) := {hdef}.
Theorem checker_{name}_record_hash_fields m tier i :
  checker_{name}_record_hash (recordWords {schema} m tier i)={observed}.
Proof. reflexivity. Qed.
'''
            store = f'PooledStore A D {kind} {schema} eq interpret checker_{name}_record_hash'
            invoke = f'pooled_growth_store A D {kind} {schema} eq interpret checker_{name}_record_hash (heap s) (heap t) on persistent scratch (locals s 0)'
            obligations = f'(constructor_schema_wf {constructor}) ltac:(discriminate) ltac:(discriminate) Tier Rel Model'
        text += f'''Theorem checker_{name}_growth_store {params} fuel s r t on persistent scratch :
  U (locals s 0)<2 -> {store} (heap s) on persistent scratch ->
  exec AguaCheckerSourceProgram fuel checker_{name}_growth_source s=Ok (r,t) ->
  r=Normal /\\ {store} (heap t) on persistent scratch.
Proof.
  intros Tier Rel Run.
  assert (Layout:TierLayout {schema} (heap s) (locals s 0)).
  {{ eapply store_tier_layout; [exact Tier|exact Rel]. }}
  destruct (checker_{name}_whole_growth_execution fuel s r t Layout Run) as [Signal [Model Frame]].
  exact (conj Signal ({invoke} {obligations})).
Qed.
Print Assumptions checker_{name}_growth_store.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerGrowthStore.v').write_text(text)
    print('Generated nineteen actual full-growth logical store refinements.')


if __name__ == '__main__':
    main()
