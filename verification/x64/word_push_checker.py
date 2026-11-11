#!/usr/bin/env python3
"""Prove complete literal bvar_push/param_push functions, including real growth."""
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
    instances = [('bvar_push', 'CBVar'), ('param_push', 'CParam')]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, _ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Complete actual one-word insertion functions preserve the logical store
  through checked append, optional full growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaWordPushInvoke
  AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaWordPushInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, constructor in instances:
        index = indices[name]
        schema = f'(constructorSchema {constructor})'
        kind = f'(constructorKind {constructor})'
        text += f'''Theorem checker_{name}_complete_definition : AguaCheckerSourceFn{index:04d}=completeWordPush {schema}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_complete_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (completeWordPush {schema}).
Proof. rewrite <-checker_{name}_complete_definition; vm_compute; reflexivity. Qed.
'''
        for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'on')]:
            binder = ' on' if tier else ''
            result = f'(count {schema} (heap state) (W {tier}))'
            handle = f'(decode (makeHandle {schema} (W {tier}) {result}))'
            persistent = f'(push eqb persistent key dd {handle})' if not tier else 'persistent'
            scratch = f'(push eqb scratch key dd {handle})' if tier else 'scratch'
            args_tail = 'on persistent scratch' if tier else 'persistent scratch'
            text += f'''Theorem checker_{name}_complete_{case} D fuel state key j d dd values final{binder} persistent scratch :
  WordStore D {kind} {schema} fnvWord (heap state) {on} persistent scratch ->
  keyedProbe (slotArray {schema}) (heap state) (W {tier}) (fnvWord key) key=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [W {tier};key;j] state=Ok (values,final) ->
  values=[{result}] /\\ locals final=locals state /\\
  WordStore D {kind} {schema} fnvWord (heap final) {on} {persistent} {scratch}.
Proof.
  intros Rel Probe Run.
  exact (word_push_{case} AguaCheckerSourceProgram "{name}" fuel D {kind} {schema}
    state key j d dd values final {args_tail} (constructor_schema_wf {constructor}) eq_refl Rel Probe
    checker_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_{name}_complete_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerWordPush.v').write_text(text)
    print('Generated complete actual bvar_push and param_push proofs.')


if __name__ == '__main__':
    main()
