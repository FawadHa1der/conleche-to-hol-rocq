#!/usr/bin/env python3
"""Specialize complete memo finding and sparse ID reads to pinned source code."""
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
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    ids = {n: next(i for i, f in enumerate(functions) if f[0] == n) for n in ['nsp_find', 'lsp_find']}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i // 32 for i in ids.values()}))
    text = fr'''(** The real sparse memo finder and both complete name/level getters.
    This reads physical memo values; the logical sparse-map update relation is separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDense
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLFrontIdSparseGet
  AguaCheckerFrontIdDecoding AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDense
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLFrontIdSparseGet.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for finder, array, stamp in [('nsp_find', 72, 64), ('lsp_find', 73, 66)]:
        text += fr'''Theorem checker_{finder}_definition : AguaCheckerSourceFn{ids[finder]:04d}=exactMemoFind (MemoSchema {array} (W {stamp})).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{finder}_lookup : lookup AguaCheckerSourceProgram "{finder}"=Some (exactMemoFind (MemoSchema {array} (W {stamp}))).
Proof. rewrite <-checker_{finder}_definition;vm_compute;reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram.\n'
    for stem, finder, dense, counter, array, stamp in [
            ('name', 'nsp_find', 64, 70, 72, 64), ('level', 'lsp_find', 65, 71, 73, 66)]:
        text += fr'''Theorem checker_{finder}_probe fuel state k1 k2 values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{finder}" [k1;k2] state=Ok(values,final) ->
  values=memoFindModel (MemoSchema {array} (W {stamp})) (heap state) k1 k2 /\ final=state /\ values<>[].
Proof. intro Run;eapply memo_find_invoke;[exact checker_{finder}_lookup|exact Run]. Qed.
Theorem checker_{stem}_get_sparse fuel state i values final :
  U (readWord (heap state) (tier0 1) (W {counter}))<=U i ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_get" [i] state=Ok(values,final) ->
  final=state /\ i<>W 18446744073709551615 /\
  exists slot steps,memoFindModel (MemoSchema {array} (W {stamp})) (heap state) i (W 0)=[W 1;slot;steps] /\
    values=[memoValue (MemoSchema {array} (W {stamp})) (heap state) slot].
Proof.
  intros Outside Run;eapply (front_id_get_sparse_invoke AguaCheckerSourceProgram fuel "{stem}_get" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" state i values final);
    [exact checker_{stem}_get_lookup|exact checker_{finder}_lookup|exact Outside|exact Run].
Qed.
Theorem checker_{stem}_get_complete fuel state i values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_get" [i] state=Ok(values,final) ->
  final=state /\
  ((U i<U (readWord (heap state) (tier0 1) (W {counter})) /\ values=[frontDenseRead (heap state) {dense} i]) \/
   (U (readWord (heap state) (tier0 1) (W {counter}))<=U i /\ i<>W 18446744073709551615 /\
    exists slot steps,memoFindModel (MemoSchema {array} (W {stamp})) (heap state) i (W 0)=[W 1;slot;steps] /\
      values=[memoValue (MemoSchema {array} (W {stamp})) (heap state) slot])).
Proof.
  intro Run;destruct (Z_lt_ge_dec (U i) (U (readWord (heap state) (tier0 1) (W {counter})))) as [Inside|Outside].
  - destruct (checker_{stem}_get_dense fuel state i values final Inside Run) as [Values State].
    split;[exact State|left;exact (conj Inside Values)].
  - apply Z.ge_le in Outside;destruct (checker_{stem}_get_sparse fuel state i values final Outside Run) as [State [Allowed Found]].
    split;[exact State|right;exact (conj Outside (conj Allowed Found))].
Qed.
Print Assumptions checker_{finder}_probe.
Print Assumptions checker_{stem}_get_complete.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSparseRead.v').write_text(text)
    print('Generated exact stamped-memo finding and complete name/level getter contracts.')


if __name__ == '__main__':
    main()
