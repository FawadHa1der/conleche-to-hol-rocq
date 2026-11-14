#!/usr/bin/env python3
"""Untrusted extraction of the six exact read-only key decision trees.

The generated literal theorem independently compares each compiled decision
against the previously embedded pinned checker function in the Rocq kernel.
Source classifier correspondence is a separate proof, not this extraction.
"""
import argparse, hashlib
from pathlib import Path
from embed_checker import Encoder, read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def decision(node, encoder):
    if isinstance(node, list) and len(node) == 2 and node[0] == 'ret':
        value = node[1]
        if not isinstance(value, list) or value[0] != 'c':
            raise ValueError('nonconstant classifier return')
        return f'(Code (W {int(value[1])}%Z))'
    if isinstance(node, list) and len(node) == 3 and node[0] == 'seq':
        branch, rest = node[1:]
        if isinstance(branch, list) and len(branch) == 4 and branch[0] == 'if' and branch[3] == 'skip':
            return f'(Choice {encoder.cond(branch[1])}\n {decision(branch[2], encoder)}\n {decision(rest, encoder)})'
    raise ValueError(f'not an early-return decision tree: {node!r}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    data, functions = read_program(source)
    encoder = Encoder('AguaCheckerSource', data)
    a.output.mkdir(parents=True, exist_ok=True)
    for group in range(1, 7):
        name, np, nl, body = functions[870+group]
        if (name, np, nl) != (f'key_at_g{group}', '3%nat', '3%nat'):
            raise ValueError('unexpected key group declaration')
        text = f'''(** Exact decision tree of pinned {name}; source semantics are proved separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyDecision.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyGroup{group}.
Definition groupDecision : decision := {decision(body, encoder)}.
Definition exactKeyGroup := FunDecl 3 3 (decisionCode groupDecision).
Definition groupValue m index count first :=
 decisionValue groupDecision (State m (localsInit [index;count;first])).
Theorem group_shape : decisionShape groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group_invoke p fuel name s index count first values final :
 lookup p name=Some exactKeyGroup ->
 invoke p(exec p fuel)name[index;count;first]s=Ok(values,final) ->
 values=[groupValue(heap s)index count first] /\\ final=s.
Proof.
 intros Lookup Run;exact (@decision_invoke p fuel name exactKeyGroup groupDecision
  [index;count;first]s values final Lookup eq_refl group_shape Run).
Qed.
Print Assumptions group_invoke.
End AguaLFrontKeyGroup{group}.
'''
        (a.output/f'AguaLFrontKeyGroup{group}.v').write_text(text)
    imports = ' '.join(f'AguaLFrontKeyGroup{g}' for g in range(1, 7))
    text = f'''(** All six key-classifier decision trees equal the exact pinned functions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL {imports}
 AguaCheckerSourcePart027 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
    for g in range(1, 7):
        text += f'''Theorem checker_key_group{g}_definition :
 AguaCheckerSourceFn{870+g:04d}=AguaLFrontKeyGroup{g}.exactKeyGroup.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_key_group{g}_lookup : lookup AguaCheckerSourceProgram "key_at_g{g}"=
 Some AguaLFrontKeyGroup{g}.exactKeyGroup.
Proof. rewrite <-checker_key_group{g}_definition;vm_compute;reflexivity. Qed.
Theorem checker_key_group{g}_invoke fuel s index count first values final :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"key_at_g{g}"
  [index;count;first]s=Ok(values,final) ->
 values=[AguaLFrontKeyGroup{g}.groupValue(heap s)index count first] /\\ final=s.
Proof. apply AguaLFrontKeyGroup{g}.group_invoke;exact checker_key_group{g}_lookup. Qed.
Print Assumptions checker_key_group{g}_invoke.
'''
    (a.output/'AguaCheckerFrontKeyGroups.v').write_text(text)
    print('Generated six exact early-return group trees and pinned comparison obligations.')


if __name__ == '__main__':
    main()
