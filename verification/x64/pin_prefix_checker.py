#!/usr/bin/env python3
"""Generate the pinned pb_check source-instance proof and exact ROM prefix."""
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
    data, functions = read_program(source)
    index, function = next((i, f) for i, f in enumerate(functions) if f[0] == 'pb_check')
    if function[1:3] != ('0%nat', '1%nat') or len(data[6]) != 21375:
        raise ValueError('pin-prefix signature or ROM data length changed')
    text = f'''(** The exact source pb_check compares all 21,375 bytes of the
    reserved pin ROM. Success preserves memory and certifies its full prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPinPrefix AguaLPinLoop AguaLPinStage
  AguaLAbiInitialHeap AguaCheckerSourceData AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLStage AguaLPinPrefix AguaLPinLoop AguaLPinStage AguaLAbiInitialHeap.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Definition checkerPinROM := AguaCheckerSourceData0006.
Lemma checker_pin_rom_length : List.length checkerPinROM=21375%nat.
Proof. vm_compute; reflexivity. Qed.
Lemma checker_pin_rom_fit : (Z.of_nat (List.length checkerPinROM)<wordModulus)%Z.
Proof. rewrite checker_pin_rom_length; vm_compute; reflexivity. Qed.
Theorem checker_pin_definition : AguaCheckerSourceFn{index:04d}=pinFunction 244 checkerPinROM.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_pin_lookup :
  lookup AguaCheckerSourceProgram "pb_check"=Some (pinFunction 244 checkerPinROM).
Proof. rewrite <-checker_pin_definition; vm_compute; reflexivity. Qed.
Theorem checker_pin_prefix fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "pb_check" [] s=Ok (values,t) ->
  values=[W 0] /\\ heap t=heap s /\\ locals t=locals s /\\
  bytes (heap s) 244=checkerPinROM++skipn (List.length checkerPinROM) (bytes (heap s) 244).
Proof.
  apply pin_invoke_success; [exact checker_pin_lookup|exact checker_pin_rom_fit].
Qed.
Theorem checker_loaded_pin_prefix table input pins mode value fuel s values t :
  heap s=setGlobal (initialHeap table input pins) mode value ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "pb_check" [] s=Ok (values,t) ->
  pins=checkerPinROM++skipn (List.length checkerPinROM) pins.
Proof.
  intros Initial Run; destruct (@checker_pin_prefix fuel s values t Run) as [_ [_ [_ Prefix]]].
  rewrite Initial in Prefix; exact Prefix.
Qed.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPinStage.v').write_text(text)
    print('Generated the exact source pb_check ROM-prefix refinement.')


if __name__ == '__main__':
    main()
