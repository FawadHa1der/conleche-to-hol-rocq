#!/usr/bin/env python3
"""Specialize existing-ID updates to both exact pinned parser putters."""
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
    ids = {n: next(i for i, f in enumerate(functions) if f[0] == n) for n in ['nsp_put', 'lsp_put']}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i // 32 for i in ids.values()}))
    encoder = Encoder('AguaCheckerSource', data)
    text = fr'''(** Actual complete existing-ID update, through the exact dense/sparse dispatch.
    Growth statements are concrete syntax, extracted from the pinned source and
    checked in the definition equation. This theorem does not execute growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoPutCode AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableUpdate
  AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoPutCode AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableUpdate.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for putter, array, stamp in [('nsp_put', 72, 64), ('lsp_put', 73, 66)]:
        fresh = functions[ids[putter]][3][1][2]
        for _ in range(3):
            if fresh[0] != 'seq':
                raise ValueError('changed memo put sequence')
            fresh = fresh[2]
        if fresh[0] != 'seq' or fresh[1][0] != 'if':
            raise ValueError('changed memo growth guard')
        grow = fresh[1][2]
        text += fr'''Definition checker_{putter}_growth : stmt := {encoder.stmt(grow)}.
Theorem checker_{putter}_definition : AguaCheckerSourceFn{ids[putter]:04d}=
  exactMemoPut (MemoSchema {array} (W {stamp})) checker_{putter}_growth.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{putter}_lookup : lookup AguaCheckerSourceProgram "{putter}"=
  Some (exactMemoPut (MemoSchema {array} (W {stamp})) checker_{putter}_growth).
Proof. rewrite <-checker_{putter}_definition;vm_compute;reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram checker_nsp_put_growth checker_lsp_put_growth.\n'
    for stem, finder, putter, dense, counter, array, stamp in [
            ('name', 'nsp_find', 'nsp_put', 64, 70, 72, 64),
            ('level', 'lsp_find', 'lsp_put', 65, 71, 73, 66)]:
        text += fr'''Theorem checker_{stem}_table_update fuel state i value values final table prior :
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table ->
  table i=Some prior -> U value<4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) (bindFront table i value).
Proof.
  intros Relation Present Fits Run;
  eapply (front_table_update_call AguaCheckerSourceProgram fuel "{stem}_put" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" checker_{putter}_growth state i value values final table prior);
    [exact checker_{stem}_put_lookup|exact checker_{finder}_lookup|exact checker_{putter}_lookup|
      discriminate|discriminate|discriminate|discriminate|exact Relation|exact Present|exact Fits|exact Run].
Qed.
Print Assumptions checker_{stem}_table_update.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontUpdate.v').write_text(text)
    print('Generated actual name/level existing-binding update theorems.')


if __name__ == '__main__':
    main()
