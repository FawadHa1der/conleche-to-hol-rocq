#!/usr/bin/env python3
"""Bind the pinned environment-record allocator to its concrete semantics."""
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
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    index = next(i for i, f in enumerate(functions) if f[0] == 'erec_alloc')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLErecAlloc AguaLErecAllocMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_erec_alloc_definition:
 AguaCheckerSourceFn{index:04d}=allocFunction.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_erec_alloc_lookup:
 lookup AguaCheckerSourceProgram "erec_alloc"=Some allocFunction.
Proof. rewrite <-checker_erec_alloc_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_erec_alloc_meaning fuel s size values final:
 PoolSmall(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_alloc"[size]s=Ok(values,final)->
 locals final=locals s/\\exists base,values=[base]/\\Outcome(heap s)size base(heap final).
Proof.
 intros Small Run;exact(AguaLErecAllocMeaning.meaning AguaCheckerSourceProgram fuel "erec_alloc"
  s size values final checker_erec_alloc_lookup Small Run).
Qed.
Print Assumptions checker_erec_alloc_meaning.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerErecAlloc.v').write_text(text)
    print('Generated exact erec_alloc binding and meaning wrapper; not compiled.')


if __name__ == '__main__':
    main()
