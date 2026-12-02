#!/usr/bin/env python3
"""Bind the exact fifteen operation branches and original pin-read prefix."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import Encoder, read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    data, functions = read_program(source)
    index, function = next((i, f) for i, f in enumerate(functions) if f[0] == 'nat_op_deps')
    statements, tail = [], function[3]
    while tail[0] == 'seq':
        statements.append(tail[1])
        tail = tail[2]
    assert tail == ['ret', ['c', '0'], ['c', '0']]
    assert len(statements) == 31
    arms = []
    for key, statement in enumerate(statements[16:], 2):
        assert statement[0] == 'if' and statement[1] == ['cmp', 'eq', ['v', '0'], ['v', str(key)]]
        assert statement[3] == 'skip'
        body = statement[2]
        assert body[0] == 'seq' and body[1][:3] == ['call', ['17'], 'iw_alloc']
        amount = int(body[1][3][0][1])
        body = body[2]
        values = []
        while body[0] == 'seq':
            write = body[1]
            assert write[:3] == ['s64', '200', ['b', 'add', ['v', '17'], ['c', str(len(values))]]]
            assert write[3][0] == 'v'
            values.append(int(write[3][1]))
            body = body[2]
        assert body == ['ret', ['v', '17'], ['c', str(amount)]] and amount == len(values)
        arms.append((key, values))
    arm_literal = '[' + ';'.join(f'({key}%nat,[' + ';'.join(f'{v}%nat' for v in values) + '])' for key, values in arms) + ']'
    encoder = Encoder('AguaCheckerSource', data)
    for offset, statement in enumerate(statements[1:16]):
        assert statement == ['set', str(offset + 2), ['l64', '200', ['b', 'add', ['v', '1'], ['c', str(offset)]]]]
    body = '(AguaLNatDepsReads.reads 0 15 (AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms))'
    body = f'(Seq {encoder.stmt(statements[0])} {body})'
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLNatDepsBranch AguaLNatDepsDispatch AguaLNatDepsReads
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerNatDepsArms:list(nat*list nat):={arm_literal}.
Definition checkerNatDepsBody:={body}.
Theorem checker_nat_deps_definition:AguaCheckerSourceFn{index:04d}=FunDecl 1 18 checkerNatDepsBody.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_nat_deps_lookup:lookup AguaCheckerSourceProgram "nat_op_deps"=Some(FunDecl 1 18 checkerNatDepsBody).
Proof. rewrite <-checker_nat_deps_definition;vm_compute;reflexivity. Qed.
Theorem checker_nat_deps_indices:
 Forall(fun arm=>Forall(fun index=>index<>17%nat)(snd arm))checkerNatDepsArms.
Proof. repeat constructor;lia. Qed.
Print Assumptions checker_nat_deps_lookup.
Print Assumptions checker_nat_deps_indices.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatDepsShape.v').write_text(text)
    print('Generated exact fifteen allocation branches and actual pin-read prefix.')


if __name__ == '__main__':
    main()
