#!/usr/bin/env python3
"""Tie the full original zero/nanon push bodies to the proved store refinement.

The actual growth subtree is retained verbatim. The proof derives that its
guard is false from a missing nullary key; this generator does not remove it.
"""
import argparse
import hashlib
from pathlib import Path
from embed_checker import Encoder, read_program

ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source program changed')
    data, functions = read_program(source)
    encoder = Encoder('AguaCheckerSource', data)
    instances = [('zero_push', 8, 9, 8, 'CZero', 'zeroNode', 'ZeroNode', 'zero_node_unique'),
                 ('nanon_push', 33, 34, 34, 'CAnon', 'anonNode', 'AnonNode', 'anon_node_unique')]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, *_ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j//32 for j in indices.values()}))
    text = f'''(** Exact original source functions, retaining their actual growth branches. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, ra, sa, ca, constructor, node, key, unique in instances:
        index = indices[name]
        body = functions[index][3]
        statements = []
        while isinstance(body, list) and body[0] == 'seq':
            statements.append(body[1])
            body = body[2]
        if len(statements) != 10 or statements[-1][0] != 'if' or body != ['ret', ['v', '2']]:
            raise ValueError(f'expected complete nullary push structure: {name}')
        growth = encoder.stmt(statements[-1][2])
        text += f'''Definition checker_{name}_growth : stmt := {growth}.
Theorem checker_{name}_definition : AguaCheckerSourceFn{index:04d}=
  exactNullaryPush {ra} {sa} (W {ca}) checker_{name}_growth.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_lookup : lookup AguaCheckerSourceProgram "{name}"=
  Some (exactNullaryPush {ra} {sa} (W {ca}) checker_{name}_growth).
Proof. rewrite <-checker_{name}_definition; vm_compute; reflexivity. Qed.
'''
        for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'on')]:
            on_binder = ' on' if tier else ''
            handle = f'(decode (makeHandle (constructorSchema {constructor}) (W {tier}) (W 0)))'
            p_after = f'(push (fun _ _=>true) persistent {key} dd {handle})' if not tier else 'persistent'
            s_after = f'(push (fun _ _=>true) scratch {key} dd {handle})' if tier else 'scratch'
            text += f'''Theorem checker_{name}_{case} D fuel state persistent scratch{on_binder} j d values final dd :
  NullaryStore {node} D (constructorKind {constructor}) (constructorSchema {constructor})
    (heap state) {on} persistent scratch ->
  storeProbe (constructorSchema {constructor}) (heap state) (W {tier}) (fun _=>true) true (W 0) nullaryHash=
    [W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [W {tier};j] state=Ok (values,final) ->
  values=[W 0] /\\ locals final=locals state /\\
  NullaryStore {node} D (constructorKind {constructor}) (constructorSchema {constructor}) (heap final) {on}
    {p_after} {s_after}.
Proof.
  intros Rel Probe Run; apply nullary_push_{case} with (p:=AguaCheckerSourceProgram) (name:="{name}")
    (fuel:=fuel) (growth:=checker_{name}_growth) (state:=state) (j:=j) (d:=d);
    [exact {unique}|apply constructor_schema_wf|reflexivity|exact Rel|exact Probe|exact checker_{name}_lookup|exact Run].
Qed.
Print Assumptions checker_{name}_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNullaryPush.v').write_text(text)
    print('Generated complete actual zero_push/nanon_push store refinement.')


if __name__ == '__main__':
    main()
