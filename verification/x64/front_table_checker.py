#!/usr/bin/env python3
"""Specialize logical parser ID reading and dense updates to actual staged calls."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    text = r'''(** Actual parser name/level reads and dense updates of the full table relation.
    The relation is restricted to machine-word IDs; sparse insertion remains separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableAppend
  AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableAppend.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
'''
    for stem, finder, putter, dense, counter, array, stamp in [
            ('name', 'nsp_find', 'nsp_put', 64, 70, 72, 64),
            ('level', 'lsp_find', 'lsp_put', 65, 71, 73, 66)]:
        text += fr'''Theorem checker_{stem}_table_get fuel state i values final table :
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_get" [i] state=Ok(values,final) ->
  final=state /\ exists value,table i=Some value /\ values=[value] /\ U value<4294967296.
Proof.
  intros Relation Run;eapply (front_table_get AguaCheckerSourceProgram fuel "{stem}_get" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" state i values final table);
    [exact checker_{stem}_get_lookup|exact checker_{finder}_lookup|exact Relation|exact Run].
Qed.
Theorem checker_{stem}_table_append fuel state i value values final table :
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table ->
  i=readWord (heap state) (tier0 1) (W {counter}) ->
  U (evalBin BShr i (W 1))<U (len64 (heap state) (tier0 {dense})) -> U value<4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) (bindFront table i value).
Proof.
  intros Relation Frontier Room Fits Run;
  eapply (front_table_append_call AguaCheckerSourceProgram fuel "{stem}_put" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" state i value values final table);
    [exact checker_{stem}_put_lookup|discriminate|discriminate|discriminate|discriminate|
      exact Relation|exact Frontier|exact Room|exact Fits|exact Run].
Qed.
Theorem checker_{stem}_table_overwrite fuel state i value values final table :
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table ->
  U i<U (readWord (heap state) (tier0 1) (W {counter})) -> U value<4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) (bindFront table i value).
Proof.
  intros Relation Inside Fits Run;
  eapply (front_table_overwrite_call AguaCheckerSourceProgram fuel "{stem}_put" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" state i value values final table);
    [exact checker_{stem}_put_lookup|discriminate|discriminate|exact Relation|exact Inside|exact Fits|exact Run].
Qed.
Print Assumptions checker_{stem}_table_get.
Print Assumptions checker_{stem}_table_append.
Print Assumptions checker_{stem}_table_overwrite.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontTable.v').write_text(text)
    print('Generated actual name/level logical table read and dense-update theorems.')


if __name__ == '__main__':
    main()
