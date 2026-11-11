#!/usr/bin/env python3
"""Prove complete literal intern_app/intern_lam/intern_forall table-model refinements."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    instances = [('intern_app', 'app', 'CApp', 1073741824, 3221225472),
                 ('intern_lam', 'lam', 'CLam', 335544320, 2483027968),
                 ('intern_forall', 'forall', 'CForall', 402653184, 2550136832)]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, *_ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Complete original packed-pair interning calls refine the independent finite
  persistent/scratch table protocol, with actual lookup, insertion and growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaPackedInternCode AguaLArenaPackedInternModel AguaLArenaPackedInternCorrect AguaLArenaWordInternModel
  AguaCheckerSourceProgram AguaCheckerKeyedFind AguaCheckerPackedPush {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaGrowHash AguaLArenaPackedInternCode AguaLArenaPackedInternModel AguaLArenaPackedInternCorrect AguaLArenaWordInternModel.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, short, constructor, pb, sb in instances:
        index = indices[name]
        schema, kind = f'(constructorSchema {constructor})', f'(constructorKind {constructor})'
        text += f'''Theorem checker_{name}_complete_definition : AguaCheckerSourceFn{index:04d}=
  exactPackedIntern "{short}_find" "{short}_push" (W {pb}) (W {sb}).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_complete_lookup : lookup AguaCheckerSourceProgram "{name}"=
  Some (exactPackedIntern "{short}_find" "{short}_push" (W {pb}) (W {sb})).
Proof. rewrite <-checker_{name}_complete_definition; vm_compute; reflexivity. Qed.
Theorem checker_{name}_table_correct D fuel state a b values final on persistent scratch dd :
  PairStore D {kind} {schema} (packedFieldLow {schema}) (packedFieldHigh {schema}) fnvPair (heap state) on persistent scratch ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [a;b] state=Ok (values,final) ->
  (U a<4294967296)%Z /\\ (U b<4294967296)%Z /\\ locals final=locals state /\\ exists value,values=[value] /\\
    let '(h,persistent',scratch'):=packedInternModel D {kind} {schema} (a,b) dd on persistent scratch in
    decode value=h /\\ PairStore D {kind} {schema} (packedFieldLow {schema}) (packedFieldHigh {schema}) fnvPair (heap final) on persistent' scratch'.
Proof.
  intros Rel Run.
  exact (packed_intern_correct D {kind} {schema} AguaCheckerSourceProgram fuel "{name}" "{short}_find" "{short}_push"
    (W {pb}) (W {sb}) state a b values final on persistent scratch dd
    (constructor_schema_wf {constructor}) eq_refl ltac:(split; reflexivity) Rel
    checker_{short}_find_keyed_lookup checker_{short}_push_complete_lookup checker_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_{name}_table_correct.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPackedIntern.v').write_text(text)
    print('Generated complete actual intern_app, intern_lam and intern_forall table-model proofs.')


if __name__ == '__main__':
    main()
