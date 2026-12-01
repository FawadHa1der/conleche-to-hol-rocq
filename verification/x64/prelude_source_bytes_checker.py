#!/usr/bin/env python3
"""Kernel-identify the actual built-in ROM with the separately audited pinned source prelude."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** The literal ROM is byte-for-byte the same pinned upstream prelude
    already reconstructed by the source frontend. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInputView AguaLFrontInputList SourcePreludeBytes AguaCheckerSourceData.
Import ListNotations X64Words AguaL AguaLInputView AguaLFrontInputList.
Unset Implicit Arguments.
Theorem checker_prelude_source_bytes:
 map(fun b=>Z.to_nat(UB b))AguaCheckerSourceData0010=SourcePreludeBytes.bytes.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceData0010 SourcePreludeBytes.bytes.
Theorem checker_prelude_source_input m:
 frontInput(inputMemory 243 AguaCheckerSourceData0010 m)=SourcePreludeBytes.bytes.
Proof. unfold frontInput;rewrite input_bytes_same;exact checker_prelude_source_bytes. Qed.
Print Assumptions checker_prelude_source_input.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPreludeSourceBytes.v').write_text(TEXT)
 print('Generated exact actual ROM identity with the separately audited upstream source prelude.')
if __name__=='__main__':main()
