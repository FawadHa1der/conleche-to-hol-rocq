#!/usr/bin/env python3
"""Check actual zero_find/nanon_find bodies and specialize source/logical find proofs."""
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
    names = [('zero_find', 9, 'CZero', 'zeroNode', 'ZeroNode', 'zero_node_unique'),
             ('nanon_find', 34, 'CAnon', 'anonNode', 'AnonNode', 'anon_node_unique')]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, *_ in names}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j//32 for j in indices.values()}))
    text = f'''(** Exact original source body and lookup equations for zero_find and
    nanon_find, and their complete successful execution/logical-map theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaFindCode AguaLArenaFindReady AguaLArenaFindFunction AguaLArenaNullaryFind
  AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaFindCode AguaLArenaFindReady AguaLArenaFindFunction AguaLArenaNullaryFind.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    for name, array, constructor, node, key, unique in names:
        i = indices[name]
        text += f'''Theorem checker_{name}_definition : AguaCheckerSourceFn{i:04d}=exactNullaryFind {array}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (exactNullaryFind {array}).
Proof. rewrite <-checker_{name}_definition; vm_compute; reflexivity. Qed.
Theorem checker_{name}_execution fuel s tier hash values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [tier;hash] s=Ok (values,final) ->
  values=nullaryProbe {array} (heap s) tier hash /\\ final=s /\\ values<>[].
Proof. apply exact_find_invoke; exact checker_{name}_lookup. Qed.
Theorem checker_{name}_logical D fuel s tier tb values final :
  NullaryTier {node} D (constructorKind {constructor}) (constructorSchema {constructor}) (heap s) tier tb ->
  TierLayout (constructorSchema {constructor}) (heap s) tier ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [tier;nullaryHash] s=Ok (values,final) ->
  final=s /\\ NullaryFindResult {node} D (constructorKind {constructor}) (constructorSchema {constructor}) tier tb {key} values.
Proof.
  intros Rel Layout Run; apply nullary_find_correct with (p:=AguaCheckerSourceProgram) (name:="{name}")
    (fuel:=fuel) (m:=heap s); [exact {unique}|reflexivity|exact checker_{name}_lookup|exact Rel|exact Layout|exact Run].
Qed.
'''
    text += 'Print Assumptions checker_zero_find_logical.\nPrint Assumptions checker_nanon_find_logical.\n'
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerNullaryFind.v').write_text(text)
    print('Generated actual zero_find/nanon_find logical-map specialization.')


if __name__ == '__main__':
    main()
