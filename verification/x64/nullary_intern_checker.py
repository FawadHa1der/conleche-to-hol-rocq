#!/usr/bin/env python3
"""Specialize the complete actual zero/nanon interning protocol proofs."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program

ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source program changed')
    _, functions = read_program(source)
    instances = [('intern_zero', 'zero_find', 'zero_push', 'CZero', 'zeroNode', 'ZeroNode', 'zero_node_unique'),
                 ('intern_nanon', 'nanon_find', 'nanon_push', 'CAnon', 'anonNode', 'AnonNode', 'anon_node_unique')]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, *_ in instances}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j//32 for j in indices.values()}))
    text = f'''(** Complete original zero/anonymous source calls, linked to all actual callees. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternModel AguaLArenaNullaryInternCorrect AguaCheckerSourceProgram
  AguaCheckerNullaryFind AguaCheckerNullaryPush {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternModel AguaLArenaNullaryInternCorrect.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, find, push, constructor, node, key, unique in instances:
        index = indices[name]
        text += f'''Theorem checker_{name}_definition : AguaCheckerSourceFn{index:04d}=exactNullaryIntern "{find}" "{push}".
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (exactNullaryIntern "{find}" "{push}").
Proof. rewrite <-checker_{name}_definition; vm_compute; reflexivity. Qed.
Theorem checker_{name}_correct D fuel state on persistent scratch values final dd :
  NullaryStore {node} D (constructorKind {constructor}) (constructorSchema {constructor})
    (heap state) on persistent scratch ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [] state=Ok (values,final) ->
  locals final=locals state /\\ exists value,values=[value] /\\
    let '(h,persistent',scratch'):=nullaryInternModel {node} D (constructorKind {constructor})
      (constructorSchema {constructor}) {key} dd on persistent scratch in
    decode value=h /\\ NullaryStore {node} D (constructorKind {constructor}) (constructorSchema {constructor})
      (heap final) on persistent' scratch'.
Proof.
  intros Rel Run; apply nullary_intern_correct with (p:=AguaCheckerSourceProgram) (fuel:=fuel)
    (name:="{name}") (findName:="{find}") (pushName:="{push}") (growth:=checker_{push}_growth);
    [exact {unique}|apply constructor_schema_wf|reflexivity|split; reflexivity|exact Rel|
     exact checker_{find}_lookup|exact checker_{push}_lookup|exact checker_{name}_lookup|exact Run].
Qed.
Print Assumptions checker_{name}_correct.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerNullaryIntern.v').write_text(text)
    print('Generated complete actual intern_zero/intern_nanon protocol refinement.')


if __name__ == '__main__':
    main()
