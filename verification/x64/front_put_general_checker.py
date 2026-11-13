#!/usr/bin/env python3
"""Link complete growing name/level setters to exact frontend table semantics."""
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
    text = r'''(** Exact successful name/level table insertion and subsequent reads,
    with both actual sparse growth implementations included. Semantic arena
    handle interpretation and whole parser acceptance remain separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout
  AguaLArenaMemoGrowCode AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourcePutGeneral
  AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontUpdate
  AguaCheckerFrontGrow AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoGrowCode
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourcePutGeneral.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram checker_nsp_put_growth checker_lsp_put_growth.
'''
    for stem, finder, putter, dense, counter, array, stamp in [
            ('name', 'nsp_find', 'nsp_put', 64, 70, 72, 64),
            ('level', 'lsp_find', 'lsp_put', 65, 71, 73, 66)]:
        text += fr'''Theorem checker_{stem}_source_put_general fuel state i value values final table :
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table -> U value<4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) ((wordId i,value)::table).
Proof.
  intros Relation Fits Run;
  eapply (front_source_put_general AguaCheckerSourceProgram fuel "{stem}_put" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" state i value values final table);
    [exact checker_{stem}_put_lookup|exact checker_{finder}_lookup|
      rewrite <-checker_{putter}_growth_definition;exact checker_{putter}_lookup|
      discriminate|discriminate|discriminate|discriminate|discriminate|exact Relation|exact Fits|exact Run].
Qed.
Theorem checker_{stem}_source_get_after_put putFuel getFuel state i value putValues middle getValues final table :
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap state) table -> U value<4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram putFuel) "{stem}_put" [i;value] state=Ok(putValues,middle) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram getFuel) "{stem}_get" [i] middle=Ok(getValues,final) ->
  putValues=[W 0] /\ getValues=[value] /\ final=middle /\ locals final=locals state /\
  FrontSourceTable {dense} (W {counter}) (MemoSchema {array} (W {stamp})) (heap final) ((wordId i,value)::table).
Proof.
  intros Relation Fits PutRun GetRun;
  eapply (front_source_get_after_put AguaCheckerSourceProgram putFuel getFuel "{stem}_put" "{stem}_get" {dense} (W {counter})
    (MemoSchema {array} (W {stamp})) "{finder}" "{putter}" state i value putValues middle getValues final table);
    [exact checker_{stem}_put_lookup|exact checker_{stem}_get_lookup|exact checker_{finder}_lookup|
      rewrite <-checker_{putter}_growth_definition;exact checker_{putter}_lookup|
      discriminate|discriminate|discriminate|discriminate|discriminate|exact Relation|exact Fits|exact PutRun|exact GetRun].
Qed.
Print Assumptions checker_{stem}_source_put_general.
Print Assumptions checker_{stem}_source_get_after_put.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontPutGeneral.v').write_text(text)
    print('Generated complete growing frontend put/get source refinement.')


if __name__ == '__main__':
    main()
