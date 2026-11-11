#!/usr/bin/env python3
"""Check original field-bearing exact-table finds against their renamed template."""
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
    instances = [('app_find', 5, 2), ('bvar_find', 23, 1), ('const_find', 19, 2), ('fvar_find', 26, 2), ('forall_find', 30, 2),
                 ('imax_find', 13, 2), ('lam_find', 28, 2), ('max_find', 11, 2),
                 ('param_find', 15, 1), ('sort_find', 17, 1), ('succ_find', 7, 1)]
    indices = {name: i for i, (name, *_rest) in enumerate(functions)}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({indices[n]//32 for n, *_ in instances}))
    text = f'''(** Unchanged original exact-table find bodies and their complete execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSchemas AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaFindRenaming AguaLArenaKeyedProbe
  AguaLArenaKeyedFindCall AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSchemas AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaFindRenaming AguaLArenaKeyedProbe AguaLArenaKeyedFindCall.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    for name, array, nk in instances:
        params = ['key'+str(j+1) for j in range(nk)]
        keys = '['+';'.join(params)+']'
        inputs = '[tier;'+';'.join(params)+';hash]'
        text += fr'''Theorem checker_{name}_keyed_definition : AguaCheckerSourceFn{indices[name]:04d}=exactKeyedFind {array} {nk}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_keyed_lookup : lookup AguaCheckerSourceProgram "{name}"=Some (exactKeyedFind {array} {nk}).
Proof. rewrite <-checker_{name}_keyed_definition; vm_compute; reflexivity. Qed.
Theorem checker_{name}_keyed_execution fuel s tier {' '.join(params)} hash values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" {inputs} s=Ok (values,final) ->
  values=keyedProbe {array} (heap s) tier hash (exactKeyWord {keys}) /\ final=s /\ values<>[].
Proof.
  exact (keyed_find_invoke AguaCheckerSourceProgram "{name}" {array} {nk} fuel s tier {keys} hash values final
    eq_refl checker_{name}_keyed_lookup).
Qed.
Print Assumptions checker_{name}_keyed_execution.
'''
    text += 'Definition checker_unary_hash key := mul (evalBin BXor (W 14695981039346656037) key) (W 1099511628211).\n'
    for name, constructor in [('bvar_find', 'CBVar'), ('param_find', 'CParam'), ('sort_find', 'CSort'), ('succ_find', 'CSucc')]:
        text += fr'''Theorem checker_{name}_word_logical D fuel state tier tb key values final :
  WordTier D (constructorKind {constructor}) (constructorSchema {constructor}) checker_unary_hash (heap state) tier tb ->
  TierLayout (constructorSchema {constructor}) (heap state) tier ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [tier;key;checker_unary_hash key] state=Ok (values,final) ->
  final=state /\ WordFindResult D (constructorKind {constructor}) (constructorSchema {constructor}) tier tb key values.
Proof.
  exact (word_find_correct D (constructorKind {constructor}) (constructorSchema {constructor}) checker_unary_hash key
    AguaCheckerSourceProgram "{name}" fuel state tier tb values final checker_{name}_keyed_lookup).
Qed.
Print Assumptions checker_{name}_word_logical.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerKeyedFind.v').write_text(text)
    print('Generated eleven original exact-table find execution specializations.')


if __name__ == '__main__':
    main()
