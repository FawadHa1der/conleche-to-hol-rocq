#!/usr/bin/env python3
"""Instantiate complete EREC writes using the already audited original lookups.
Generation only; the emitted proofs still need guarded checking and auditing.
"""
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
    assert functions[473][0] == 'erec_ci' and functions[481][0] == 'erec_vg'
    common = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerSourceProgram.
'''
    ci = common + '''From ConLeche Require Import AguaCheckerDlpCopy.
From ConLeche Require Import AguaCheckerErecCi.
From ConLeche Require Import AguaLErecCiMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_ci_initialized_fields
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_ci"[index;kind]s=Ok(values,final)) :=
 AguaLErecCiMeaning.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_ci" "erec_alloc" "dlp_copy" index kind s values final
  Checked Initialized checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup Run.
Print Assumptions checker_erec_ci_initialized_fields.
'''
    vg = common + '''From ConLeche Require Import AguaCheckerErecVg.
From ConLeche Require Import AguaLErecVgMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_vg_initialized_fields
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel pointer kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Owned:U pointer+8<=U(readWord(heap s)(tier0 1)(W 129)))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_vg"[pointer;kind]s=Ok(values,final)) :=
 AguaLErecVgMeaning.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_vg" "erec_alloc" pointer kind s values final
  Checked Initialized checker_erec_vg_lookup checker_erec_alloc_lookup Owned Run.
Print Assumptions checker_erec_vg_initialized_fields.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    for name, text in [('AguaCheckerErecCiMeaning', ci), ('AguaCheckerErecVgMeaning', vg)]:
        path = args.output / (name + '.v')
        assert not path.exists(), path
        path.write_text(text)
        print(name, hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
