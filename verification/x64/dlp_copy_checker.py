#!/usr/bin/env python3
"""Bind the pinned recursive declaration-parameter copy to its concrete semantics."""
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
    index = next(i for i, f in enumerate(functions) if f[0] == 'dlp_copy')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLDlpCopy AguaLDlpCopyWords.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_dlp_copy_definition:
 AguaCheckerSourceFn{index:04d}=copyFunction "dlp_copy".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_dlp_copy_lookup:
 lookup AguaCheckerSourceProgram "dlp_copy"=Some(copyFunction "dlp_copy").
Proof. rewrite <-checker_dlp_copy_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_dlp_copy_words fuel s destination source amount values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"dlp_copy"
  [destination;source;amount]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\
 heap final=writeWords(heap s)destination(sourceWords(heap s)source(Z.to_nat(U amount))).
Proof.
 intro Run;exact(AguaLDlpCopyWords.execution_words AguaCheckerSourceProgram fuel "dlp_copy"
  s destination source amount values final checker_dlp_copy_lookup Run).
Qed.
Print Assumptions checker_dlp_copy_words.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerDlpCopy.v').write_text(text)
    print('Generated exact dlp_copy binding and ordered-copy wrapper; not compiled.')


if __name__ == '__main__':
    main()
