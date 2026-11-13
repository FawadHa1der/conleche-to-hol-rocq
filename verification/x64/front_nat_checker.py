#!/usr/bin/env python3
"""Link actual name/level reads, duplicate checks and puts to frontend Nat IDs."""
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
    ids = {n: next(i for i, f in enumerate(functions) if f[0] == n) for n in ['name_fresh', 'level_fresh']}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i // 32 for i in ids.values()}))
    text = fr'''(** Exact frontend natural-ID table operations of both actual staged setters.
    Successful duplicate checks prove table_bound false; insertion uses the
    frontend's actual cons/table_get semantics. Arena value decoding is separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoPutState
  AguaLFrontIdFresh AguaLFrontIdSparsePut AguaLFrontNatIds AguaLFrontSourceIds
  AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontUpdate AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoPutState
  AguaLFrontIdFresh AguaLFrontIdSparsePut AguaLFrontNatIds AguaLFrontSourceIds.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for stem, finder, counter in [('name', 'nsp_find', 70), ('level', 'lsp_find', 71)]:
        fresh = stem + '_fresh'
        text += fr'''Theorem checker_{fresh}_definition : AguaCheckerSourceFn{ids[fresh]:04d}=exactFrontIdFresh (W {counter}) "{finder}".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{fresh}_lookup : lookup AguaCheckerSourceProgram "{fresh}"=Some (exactFrontIdFresh (W {counter}) "{finder}").
Proof. rewrite <-checker_{fresh}_definition;vm_compute;reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram checker_nsp_put_growth checker_lsp_put_growth.\n'
    for stem, finder, putter, dense, counter, array, stamp in [
            ('name', 'nsp_find', 'nsp_put', 64, 70, 72, 64),
            ('level', 'lsp_find', 'lsp_put', 65, 71, 73, 66)]:
        text += fr'''Theorem checker_{stem}_source_get fuel state i values final table :
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_get" [i] state=Ok(values,final) ->
  final=state /\ exists value,table_get table (wordId i)=Some value /\ values=[value] /\ U value<4294967296.
Proof.
  intros Relation Run;eapply (front_source_get AguaCheckerSourceProgram fuel "{stem}_get" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" state i values final table);
    [exact checker_{stem}_get_lookup|exact checker_{finder}_lookup|exact Relation|exact Run].
Qed.
Theorem checker_{stem}_source_fresh fuel state i values final table :
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_fresh" [i] state=Ok(values,final) ->
  values=[W 0] /\ final=state /\ table_bound table (wordId i)=false.
Proof.
  intros Relation Run;eapply (front_source_fresh AguaCheckerSourceProgram fuel "{stem}_fresh" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" state i values final table);
    [exact checker_{stem}_fresh_lookup|exact checker_{finder}_lookup|exact Relation|exact Run].
Qed.
Theorem checker_{stem}_source_put fuel state i value values final table :
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table -> U value<4294967296 ->
  (FrontSparsePath (heap state) {dense} (W {counter}) i -> table_get table (wordId i)=None ->
    memoGrowNeeded (MemoSchema {array} (W {stamp})) (heap state)=false) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) ((wordId i,value)::table).
Proof.
  intros Relation Fits NoGrow Run;
  eapply (front_source_put AguaCheckerSourceProgram fuel "{stem}_put" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" checker_{putter}_growth state i value values final table);
    [exact checker_{stem}_put_lookup|exact checker_{finder}_lookup|exact checker_{putter}_lookup|
      discriminate|discriminate|discriminate|discriminate|discriminate|exact Relation|exact Fits|exact NoGrow|exact Run].
Qed.
Print Assumptions checker_{stem}_source_get.
Print Assumptions checker_{stem}_source_fresh.
Print Assumptions checker_{stem}_source_put.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontNat.v').write_text(text)
    print('Generated actual frontend natural-ID read/fresh/put correspondence.')


if __name__ == '__main__':
    main()
