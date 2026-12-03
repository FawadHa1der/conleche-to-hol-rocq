#!/usr/bin/env python3
"""Emit kernel obligations for the complete header/guard/environment closure.
The untrusted call-graph enumeration becomes a finite programCheck proposition.
"""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program, string
from erec_install_frame_scan import commands
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    bodies = {f[0]: f[3] for f in functions}
    roots = ['install_header', 'install_value_guards', 'env_push']
    selected, pending = set(), roots.copy()
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        selected.add(name)
        pending += [c[2] for c in commands(bodies[name]) if c[0] == 'call']
    assert len(selected) == 106
    names = ';'.join(string(name) for name in sorted(selected))
    text = '''From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLErecPreserved.
From ConLeche Require Import AguaLErecProtection.
From ConLeche Require Import AguaLErecProtectionCalls.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLErecPreserved AguaLErecProtection AguaLErecProtectionCalls.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    text += 'Definition checker_erec_protected_calls name:=existsb(String.eqb name)[' + names + '].\n'
    text += '''Theorem checker_erec_protected_program:
 programCheck checker_erec_protected_calls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Definition checker_erec_protected_closed:=
 checked_closed checker_erec_protected_calls AguaCheckerSourceProgram checker_erec_protected_program.
'''
    for name in roots:
        text += f'''Lemma checker_erec_protected_{name}:
 checker_erec_protected_calls {string(name)}=true.
Proof. vm_compute;reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram exec invoke checker_erec_protected_calls.\n'
    for name in roots:
        text += f'''Theorem checker_{name}_erec_preserved fuel arguments s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel){string(name)} arguments s=Ok(values,final)->
 ErecPreserved(heap s)(heap final).
Proof.
 intro Run;apply(protected_call checker_erec_protected_calls AguaCheckerSourceProgram fuel {string(name)} arguments s values final
  checker_erec_protected_closed);[exact checker_erec_protected_{name}|exact Run].
Qed.
Print Assumptions checker_{name}_erec_preserved.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    target = args.output / 'AguaCheckerErecProtection.v'
    assert not target.exists()
    target.write_text(text)
    print(target.name, hashlib.sha256(target.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
