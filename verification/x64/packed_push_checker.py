#!/usr/bin/env python3
"""Prove complete literal app_push/lam_push/forall_push functions, including real growth."""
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
    instances = [('app_push', 'CApp'), ('lam_push', 'CLam'), ('forall_push', 'CForall')]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, _ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Complete actual packed-pair insertion functions preserve the logical store
  through checked append, optional full growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke
  AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, constructor in instances:
        index = indices[name]
        schema = f'(constructorSchema {constructor})'
        kind = f'(constructorKind {constructor})'
        text += f'''Theorem checker_{name}_complete_definition : AguaCheckerSourceFn{index:04d}=completePackedPush {schema}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_complete_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (completePackedPush {schema}).
Proof. rewrite <-checker_{name}_complete_definition; vm_compute; reflexivity. Qed.
'''
        for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'on')]:
            binder = ' on' if tier else ''
            result = f'(count {schema} (heap state) (W {tier}))'
            handle = f'(decode (makeHandle {schema} (W {tier}) {result}))'
            persistent = f'(push pairEq persistent (a,b) dd {handle})' if not tier else 'persistent'
            scratch = f'(push pairEq scratch (a,b) dd {handle})' if tier else 'scratch'
            args_tail = 'on persistent scratch' if tier else 'persistent scratch'
            text += f'''Theorem checker_{name}_complete_{case} D fuel state a b j d dd values final{binder} persistent scratch :
  (U a<4294967296)%Z -> (U b<4294967296)%Z ->
  PairStore D {kind} {schema} (packedFieldLow {schema}) (packedFieldHigh {schema}) fnvPair (heap state) {on} persistent scratch ->
  keyedProbe (slotArray {schema}) (heap state) (W {tier}) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [W {tier};a;b;j] state=Ok (values,final) ->
  values=[{result}] /\\ locals final=locals state /\\
  PairStore D {kind} {schema} (packedFieldLow {schema}) (packedFieldHigh {schema}) fnvPair (heap final) {on} {persistent} {scratch}.
Proof.
  intros A B Rel Probe Run.
  exact (packed_push_{case} AguaCheckerSourceProgram "{name}" fuel D {kind} {schema}
    state a b j d dd values final {args_tail} (constructor_schema_wf {constructor}) eq_refl A B Rel Probe
    checker_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_{name}_complete_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPackedPush.v').write_text(text)
    print('Generated complete actual app_push, lam_push and forall_push proofs.')


if __name__ == '__main__':
    main()
