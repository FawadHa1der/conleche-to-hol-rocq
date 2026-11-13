#!/usr/bin/env python3
"""Specialize complete logical sparse-growth preservation to the pinned checker."""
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
    text = r'''(** Both actual sparse growth blocks preserve the complete logical ID table
    and return a genuine free-slot probe in the installed doubled region. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLFrontIdSparseRelation AguaLFrontMemoGrowthExecution AguaCheckerFrontUpdate
  AguaCheckerFrontGrow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLFrontIdSparseRelation AguaLFrontMemoGrowthExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
    for putter, array, stamp in [('nsp_put', 72, 64), ('lsp_put', 73, 66)]:
        text += fr'''Theorem checker_{putter}_growth_preserves fuel state signal final table :
  FrontSparseRelation (MemoSchema {array} (W {stamp})) (heap state) table ->
  locals state 6=memoStamp (MemoSchema {array} (W {stamp})) (heap state) ->
  locals state 7=memoBase (MemoSchema {array} (W {stamp})) (heap state) ->
  locals state 8=memoCount (MemoSchema {array} (W {stamp})) (heap state) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) checker_{putter}_growth state=Ok(signal,final) ->
  signal=Normal /\ (forall x,(x<3)%nat -> locals final x=locals state x) /\
  FrontSparseRelation (MemoSchema {array} (W {stamp})) (heap final) table /\
  locals final 6=memoStamp (MemoSchema {array} (W {stamp})) (heap final) /\
  memoSlotProbe {array} (heap final) (locals state 0) (locals state 1)
    (memoStamp (MemoSchema {array} (W {stamp})) (heap final))
    (memoBase (MemoSchema {array} (W {stamp})) (heap final))
    (memoCount (MemoSchema {array} (W {stamp})) (heap final))=[W 0;locals final 4;locals final 9].
Proof.
  intros Relation Epoch Base Count Run;rewrite checker_{putter}_growth_definition in Run;
  exact (front_memo_growth_execution AguaCheckerSourceProgram fuel (MemoSchema {array} (W {stamp}))
    state signal final table ltac:(discriminate) Relation Epoch Base Count Run).
Qed.
Print Assumptions checker_{putter}_growth_preserves.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontGrowth.v').write_text(text)
    print('Generated both actual complete logical sparse growth refinements.')


if __name__ == '__main__':
    main()
