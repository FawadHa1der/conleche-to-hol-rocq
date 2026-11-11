#!/usr/bin/env python3
"""Prove complete literal max_push/imax_push reader/column functions, including real growth."""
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
    instances = [('max_push', 'CMax', 56), ('imax_push', 'CIMax', 57)]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, _, _ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Complete actual sort/succ insertions compute their derived columns and preserve
  both column/store relations through checked append, growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairFind AguaLArenaPackKey
  AguaCheckerSourceData AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairFind AguaLArenaPackKey.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, constructor, col in instances:
        index = indices[name]
        schema = f'(constructorSchema {constructor})'
        kind = f'(constructorKind {constructor})'
        text += f'''Theorem checker_{name}_complete_definition : AguaCheckerSourceFn{index:04d}=completePairColumnPush {schema} {col} AguaCheckerSourceData0000.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_complete_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (completePairColumnPush {schema} {col} AguaCheckerSourceData0000).
Proof. rewrite <-checker_{name}_complete_definition; vm_compute; reflexivity. Qed.
'''
        for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'on')]:
            binder = ' on' if tier else ''
            result = f'(count {schema} (heap state) (W {tier}))'
            handle = f'(decode (makeHandle {schema} (W {tier}) {result}))'
            persistent = f'(push pairEq persistent (a,b) (pairHasParam AguaCheckerSourceData0000 (heap state) a b) {handle})' if not tier else 'persistent'
            scratch = f'(push pairEq scratch (a,b) (pairHasParam AguaCheckerSourceData0000 (heap state) a b) {handle})' if tier else 'scratch'
            args_tail = 'on persistent scratch' if tier else 'persistent scratch'
            text += f'''Theorem checker_{name}_complete_{case} fuel state a b j d values final{binder} persistent scratch :
  (U a<4294967296)%Z -> (U b<4294967296)%Z ->
  PackedColumnStore word {kind} {schema} {col} (W 0) (fun x=>x) fnvPair (heap state) {on} persistent scratch ->
  keyedProbe (slotArray {schema}) (heap state) (W {tier}) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [W {tier};a;b;j] state=Ok (values,final) ->
  values=[{result}] /\\ locals final=locals state /\\
  PackedColumnStore word {kind} {schema} {col} (W 0) (fun x=>x) fnvPair (heap final) {on} {persistent} {scratch}.
Proof.
  intros A B Rel Probe Run.
  exact (pair_column_push_{case} AguaCheckerSourceProgram "{name}" fuel {kind} {schema} {col} AguaCheckerSourceData0000
    state a b j d values final {args_tail} (constructor_schema_wf {constructor}) eq_refl A B ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Rel Probe
    checker_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_{name}_complete_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPairColumnPush.v').write_text(text)
    print('Generated complete actual max_push and imax_push proofs.')


if __name__ == '__main__':
    main()
