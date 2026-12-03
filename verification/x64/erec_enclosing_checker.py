#!/usr/bin/env python3
"""Bind the enclosing EREC calls and instantiated initialized-call proofs.
Generation only: emitted Rocq remains uncompiled until a guarded firstcheck.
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
    ci = next(i for i, f in enumerate(functions) if f[0] == 'erec_ci')
    vg = next(i for i, f in enumerate(functions) if f[0] == 'erec_vg')
    assert (ci, vg) == (473, 481)
    common = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerSourceProgram.
'''
    ci_text = common + f'''From ConLeche Require Import AguaCheckerSourcePart{ci//32:03d}.
From ConLeche Require Import AguaCheckerDlpCopy.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiReservations.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLErecCiCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_erec_ci_definition:
 AguaCheckerSourceFn{ci:04d}=ciFunction "erec_alloc" "dlp_copy".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_erec_ci_lookup:
 lookup AguaCheckerSourceProgram "erec_ci"=Some(ciFunction "erec_alloc" "dlp_copy").
Proof. rewrite <-checker_erec_ci_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_ci_initialized_reservations
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_ci"[index;kind]s=Ok(values,final)) :=
 AguaLErecCiReservations.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_ci" "erec_alloc" "dlp_copy" index kind s values final
  Checked Initialized checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup Run.
Print Assumptions checker_erec_ci_initialized_reservations.
'''
    vg_text = common + f'''From ConLeche Require Import AguaCheckerSourcePart{vg//32:03d}.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgEntry.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLErecVgCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_erec_vg_definition:
 AguaCheckerSourceFn{vg:04d}=vgFunction "erec_alloc".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_erec_vg_lookup:
 lookup AguaCheckerSourceProgram "erec_vg"=Some(vgFunction "erec_alloc").
Proof. rewrite <-checker_erec_vg_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_vg_initialized_reservation
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel pointer kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_vg"[pointer;kind]s=Ok(values,final)) :=
 AguaLErecVgEntry.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_vg" "erec_alloc" pointer kind s values final
  Checked Initialized checker_erec_vg_lookup checker_erec_alloc_lookup Run.
Print Assumptions checker_erec_vg_initialized_reservation.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    for name, text in [('AguaCheckerErecCi', ci_text), ('AguaCheckerErecVg', vg_text)]:
        path = args.output / (name + '.v')
        assert not path.exists(), path
        path.write_text(text)
        print(name, hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
