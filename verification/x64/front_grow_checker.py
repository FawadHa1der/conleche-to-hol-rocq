#!/usr/bin/env python3
"""Specialize complete memo-growth execution to both pinned frontend putters."""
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
    text = r'''(** Actual sparse name/level growth blocks, definitionally checked against
    the pinned whole putter definitions. Logical map preservation is separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLArenaMemoGrowBlock
  AguaCheckerFrontUpdate AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLArenaMemoGrowBlock.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
    for putter, array, stamp in [('nsp_put', 72, 64), ('lsp_put', 73, 66)]:
        text += fr'''Theorem checker_{putter}_growth_definition : checker_{putter}_growth=memoGrowBlock (MemoSchema {array} (W {stamp})).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{putter}_growth_execution fuel state signal final :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) checker_{putter}_growth state=Ok(signal,final) ->
  signal=Normal /\ (forall x,(x<3)%nat -> locals final x=locals state x) /\
  locals final 6=locals state 6 /\ locals final 7=add (locals state 7) (locals state 8) /\
  locals final 8=mul (locals state 8) (W 2) /\
  memoGrowAt (MemoSchema {array} (W {stamp})) (locals state 6) (locals state 7) (locals state 8) (heap state)=
    Some(heap final,locals final 5) /\
  memoSlotProbe {array} (heap final) (locals state 0) (locals state 1) (locals state 6)
    (add (locals state 7) (locals state 8)) (mul (locals state 8) (W 2))=[W 0;locals final 4;locals final 9].
Proof. rewrite checker_{putter}_growth_definition;apply memo_grow_block. Qed.
Print Assumptions checker_{putter}_growth_definition.
Print Assumptions checker_{putter}_growth_execution.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontGrow.v').write_text(text)
    print('Generated both actual sparse frontend growth refinements.')


if __name__ == '__main__':
    main()
