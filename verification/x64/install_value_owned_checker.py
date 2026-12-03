#!/usr/bin/env python3
"""Bind actual install_value and discharge its static preservation premises.
Generation only; the emitted source needs guarded compilation and auditing.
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
    assert functions[806][0] == 'install_value'
    text = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerSourcePart025.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerDlpCopy.
From ConLeche Require Import AguaCheckerErecCi.
From ConLeche Require Import AguaCheckerErecVg.
From ConLeche Require Import AguaCheckerErecProtection.
From ConLeche Require Import AguaLInstallValueCode.
From ConLeche Require Import AguaLInstallValueOwned.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLInstallValueCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_install_value_definition:
 AguaCheckerSourceFn0806=ivFunction "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_install_value_lookup:
 lookup AguaCheckerSourceProgram "install_value"=
 Some(ivFunction "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg").
Proof. rewrite <-checker_install_value_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checker_erec_protected_calls.
Definition checker_install_value_owned_fields
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index view ciKind vgKind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_value"
  [index;view;ciKind;vgKind]s=Ok(values,final)) :=
 AguaLInstallValueOwned.loaded checker_erec_protected_calls AguaCheckerSourceProgram
  initFuel initName initArgs table input pins mode modeValue initialLocals initValues
  fuel "install_value" "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg" "erec_alloc" "dlp_copy"
  index view ciKind vgKind s values final Checked Initialized checker_install_value_lookup
  checker_erec_ci_lookup checker_erec_vg_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup
  checker_erec_protected_closed checker_erec_protected_install_header
  checker_erec_protected_install_value_guards checker_erec_protected_env_push Run.
Print Assumptions checker_install_value_owned_fields.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    target = args.output / 'AguaCheckerInstallValueOwned.v'
    assert not target.exists()
    target.write_text(text)
    print(target.name, hashlib.sha256(target.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
