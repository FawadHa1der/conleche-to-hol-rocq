#!/usr/bin/env python3
"""Link exact frontend name/level operations to physical arena meanings."""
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
    text = r'''(** Actual frontend reads, duplicate checks and setters at exact Syntax
    names and levels. Name meanings use finite physical record/pool decoding;
    level meanings use the observed graph and that physical name decoder. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState
  AguaLFrontNatIds AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaCheckerFrontNat AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontUpdate
  AguaCheckerFrontGrow AguaCheckerFrontIdEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLFrontNatIds
  AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram checker_nsp_put_growth checker_lsp_put_growth.
'''
    for stem, finder, putter, table, meaning, graph in [
            ('name', 'nsp_find', 'nsp_put', 'FrontNameTable', 'FrontNameMeaning', ''),
            ('level', 'lsp_find', 'lsp_put', 'FrontLevelTable levels', 'FrontLevelMeaning levels', 'levels ')]:
        text += fr'''Theorem checker_{stem}_semantic_get {graph}fuel state i returned final handles values :
  {table} (heap state) handles values ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_get" [i] state=Ok(returned,final) ->
  final=state /\ exists h value,returned=[h] /\ U h<4294967296 /\
    table_get values (wordId i)=Some value /\ {meaning} (heap state) h value.
Proof.
  intros Table Run;exact (front_{stem}_table_get {graph}AguaCheckerSourceProgram fuel "{stem}_get" "{finder}"
    state i returned final handles values checker_{stem}_get_lookup checker_{finder}_lookup Table Run).
Qed.
Theorem checker_{stem}_semantic_fresh {graph}fuel state i returned final handles values :
  {table} (heap state) handles values ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_fresh" [i] state=Ok(returned,final) ->
  returned=[W 0] /\ final=state /\ table_bound values (wordId i)=false.
Proof.
  intros Table Run;exact (front_{stem}_table_fresh {graph}AguaCheckerSourceProgram fuel "{stem}_fresh" "{finder}"
    state i returned final handles values checker_{stem}_fresh_lookup checker_{finder}_lookup Table Run).
Qed.
Theorem checker_{stem}_semantic_put names levels fuel state i h value returned final handles values :
  NameLevelState names levels (heap state) -> {table} (heap state) handles values ->
  {meaning} (heap state) h value -> U h<4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;h] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ NameLevelState names levels (heap final) /\
  {table} (heap final) ((wordId i,h)::handles) ((wordId i,value)::values).
Proof.
  intros State Table Meaning Fits Run.
  destruct (checker_front_id_frame "{stem}_put" fuel [i;h] state returned final ltac:(cbn [checkerFrontIdNames In];tauto) Run)
    as [Locals Frame].
  eapply (front_{stem}_table_put names levels AguaCheckerSourceProgram fuel "{stem}_put" "{finder}" "{putter}"
    state i h value returned final handles values);
    [exact checker_{stem}_put_lookup|exact checker_{finder}_lookup|
      rewrite <-checker_{putter}_growth_definition;exact checker_{putter}_lookup|
      exact State|exact Frame|exact Table|exact Meaning|exact Fits|exact Run].
Qed.
Print Assumptions checker_{stem}_semantic_get.
Print Assumptions checker_{stem}_semantic_fresh.
Print Assumptions checker_{stem}_semantic_put.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDecoded.v').write_text(text)
    print('Generated all six actual semantic name/level ID operations.')


if __name__ == '__main__':
    main()
