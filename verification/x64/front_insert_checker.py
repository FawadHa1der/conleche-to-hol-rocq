#!/usr/bin/env python3
"""Specialize complete table insertion without sparse growth to the pinned parser."""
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
    text = r'''(** Actual name/level insertion, including fresh sparse keys.
    Only new keys taking the sparse path require the actual growth test to be false. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoPutState
  AguaLFrontIdSparsePut AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTablePut
  AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontUpdate AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoPutState
  AguaLFrontIdSparsePut AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTablePut.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram checker_nsp_put_growth checker_lsp_put_growth.
'''
    for stem, finder, putter, dense, counter, array, stamp in [
            ('name', 'nsp_find', 'nsp_put', 64, 70, 72, 64),
            ('level', 'lsp_find', 'lsp_put', 65, 71, 73, 66)]:
        text += fr'''Theorem checker_{stem}_table_put fuel state i value values final table :
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table -> U value<4294967296 ->
  (FrontSparsePath (heap state) {dense} (W {counter}) i -> table i=None ->
    memoGrowNeeded (MemoSchema {array} (W {stamp})) (heap state)=false) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) (bindFront table i value).
Proof.
  intros Relation Fits NoGrow Run;
  eapply (front_table_put_call AguaCheckerSourceProgram fuel "{stem}_put" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" checker_{putter}_growth state i value values final table);
    [exact checker_{stem}_put_lookup|exact checker_{finder}_lookup|exact checker_{putter}_lookup|
      discriminate|discriminate|discriminate|discriminate|discriminate|exact Relation|exact Fits|exact NoGrow|exact Run].
Qed.
Print Assumptions checker_{stem}_table_put.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontInsert.v').write_text(text)
    print('Generated actual name/level fresh sparse insertion theorems.')


if __name__ == '__main__':
    main()
