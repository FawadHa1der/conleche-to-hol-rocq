#!/usr/bin/env python3
"""Prove complete literal intern_bvar/intern_param table-model refinements."""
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
    instances = [('intern_bvar', 'bvar', 'CBVar', 0, 2147483648),
                 ('intern_param', 'param', 'CParam', 268435456, 2415919104)]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, *_ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Complete original word interning calls refine the independent finite
  persistent/scratch table protocol, with actual lookup, insertion and growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaWordInternCorrect
  AguaCheckerSourceProgram AguaCheckerKeyedFind AguaCheckerWordPush {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend
  AguaLArenaGrowHash AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaWordInternCorrect.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, short, constructor, pb, sb in instances:
        index = indices[name]
        schema, kind = f'(constructorSchema {constructor})', f'(constructorKind {constructor})'
        text += f'''Theorem checker_{name}_complete_definition : AguaCheckerSourceFn{index:04d}=
  exactWordIntern "{short}_find" "{short}_push" (W {pb}) (W {sb}).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_complete_lookup : lookup AguaCheckerSourceProgram "{name}"=
  Some (exactWordIntern "{short}_find" "{short}_push" (W {pb}) (W {sb})).
Proof. rewrite <-checker_{name}_complete_definition; vm_compute; reflexivity. Qed.
Theorem checker_{name}_table_correct D fuel state key values final on persistent scratch dd :
  WordStore D {kind} {schema} fnvWord (heap state) on persistent scratch ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [key] state=Ok (values,final) ->
  locals final=locals state /\\ exists value,values=[value] /\\
    let '(h,persistent',scratch'):=wordInternModel D {kind} {schema} key dd on persistent scratch in
    decode value=h /\\ WordStore D {kind} {schema} fnvWord (heap final) on persistent' scratch'.
Proof.
  intros Rel Run.
  exact (word_intern_correct D {kind} {schema} AguaCheckerSourceProgram fuel "{name}" "{short}_find" "{short}_push"
    (W {pb}) (W {sb}) state key values final on persistent scratch dd
    (constructor_schema_wf {constructor}) eq_refl ltac:(split; reflexivity) Rel
    checker_{short}_find_keyed_lookup checker_{short}_push_complete_lookup checker_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_{name}_table_correct.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerWordIntern.v').write_text(text)
    print('Generated complete actual intern_bvar and intern_param table-model proofs.')


if __name__ == '__main__':
    main()
