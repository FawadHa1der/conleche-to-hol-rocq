#!/usr/bin/env python3
"""Prove complete literal sort_push/succ_push reader/column functions, including real growth."""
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
    instances = [('sort_push', 'CSort', 59), ('succ_push', 'CSucc', 55)]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, _, _ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Complete actual sort/succ insertions compute their derived columns and preserve
  both column/store relations through checked append, growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke
  AguaCheckerSourceData AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, constructor, col in instances:
        index = indices[name]
        schema = f'(constructorSchema {constructor})'
        kind = f'(constructorKind {constructor})'
        text += f'''Theorem checker_{name}_complete_definition : AguaCheckerSourceFn{index:04d}=completeLevelColumnPush {schema} {col} AguaCheckerSourceData0000.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_complete_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (completeLevelColumnPush {schema} {col} AguaCheckerSourceData0000).
Proof. rewrite <-checker_{name}_complete_definition; vm_compute; reflexivity. Qed.
'''
        for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'on')]:
            binder = ' on' if tier else ''
            result = f'(count {schema} (heap state) (W {tier}))'
            handle = f'(decode (makeHandle {schema} (W {tier}) {result}))'
            persistent = f'(push eqb persistent key (levelHasParam AguaCheckerSourceData0000 (heap state) key) {handle})' if not tier else 'persistent'
            scratch = f'(push eqb scratch key (levelHasParam AguaCheckerSourceData0000 (heap state) key) {handle})' if tier else 'scratch'
            args_tail = 'on persistent scratch' if tier else 'persistent scratch'
            text += f'''Theorem checker_{name}_complete_{case} fuel state key j d values final{binder} persistent scratch :
  WordColumnStore word {kind} {schema} {col} (W 0) (fun x=>x) fnvWord (heap state) {on} persistent scratch ->
  keyedProbe (slotArray {schema}) (heap state) (W {tier}) (fnvWord key) key=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [W {tier};key;j] state=Ok (values,final) ->
  values=[{result}] /\\ locals final=locals state /\\
  WordColumnStore word {kind} {schema} {col} (W 0) (fun x=>x) fnvWord (heap final) {on} {persistent} {scratch}.
Proof.
  intros Rel Probe Run.
  exact (level_column_push_{case} AguaCheckerSourceProgram "{name}" fuel {kind} {schema} {col} AguaCheckerSourceData0000
    state key j d values final {args_tail} (constructor_schema_wf {constructor}) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Rel Probe
    checker_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_{name}_complete_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerLevelColumnPush.v').write_text(text)
    print('Generated complete actual sort_push and succ_push proofs.')


if __name__ == '__main__':
    main()
