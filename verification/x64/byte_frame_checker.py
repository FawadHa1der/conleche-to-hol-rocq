#!/usr/bin/env python3
"""Kernel-check byte-store absence in the whole pinned source checker."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    text = '''(** Every original source checker function preserves both loaded
    byte buffers. This finite syntax check is combined with the full recursive
    interpreter theorem, not assumed as a staging relation. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLNoByteWrites AguaCheckerSourceProgram AguaCheckerPinStage.
Import ListNotations AguaL AguaLNoByteWrites.
Open Scope list_scope.
Unset Implicit Arguments.
Theorem checker_source_no_byte_writes : programNoByteWrites AguaCheckerSourceProgram=true.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_source_byte_frame fuel name args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args s=Ok (values,t) ->
  BytePreserved s t.
Proof. apply call_no_byte_writes; exact checker_source_no_byte_writes. Qed.
Theorem checker_source_pin_prefix_preserved fuel name args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args s=Ok (values,t) ->
  bytes (heap s) 244=checkerPinROM++skipn (List.length checkerPinROM) (bytes (heap s) 244) ->
  bytes (heap t) 244=checkerPinROM++skipn (List.length checkerPinROM) (bytes (heap t) 244).
Proof.
  intros Run Prefix; rewrite (@checker_source_byte_frame fuel name args s values t Run 244); exact Prefix.
Qed.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerByteFrame.v').write_text(text)
    print('Generated whole source-program byte preservation obligation.')


if __name__ == '__main__':
    main()
