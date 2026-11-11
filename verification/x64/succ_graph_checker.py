#!/usr/bin/env python3
"""Specialize complete successor denotation and sort framing to literal source calls."""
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
    text = '''(** Literal complete successor calls construct the recursively interpreted value;
  literal sort calls preserve all existing level observations, including growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaColumnWordRelation AguaLArenaLevelColumnPushInvoke AguaLArenaLevelGraph
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccCallConstruction AguaLArenaSuccCallDenotation AguaLArenaSortCallLevelFrame
  AguaCheckerSourceData AguaCheckerSourceProgram AguaCheckerLevelColumnPush AguaCheckerLevelGraph.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaColumnWordRelation AguaLArenaLevelColumnPushInvoke AguaLArenaLevelGraph
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccCallConstruction AguaLArenaSuccCallDenotation AguaLArenaSortCallLevelFrame.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_sort_push_preserves_levels graph fuel state tier key j d values final :
  LevelObserved graph (heap state) -> U tier<2 -> TierLayout (constructorSchema CSort) (heap state) tier ->
  keyedProbe 17 (heap state) tier (fnvWord key) key=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "sort_push" [tier;key;j] state=Ok (values,final) ->
  LevelObserved graph (heap final).
Proof.
  intros Obs T Layout Probe Run.
  exact (sort_call_preserves_levels graph AguaCheckerSourceProgram "sort_push" fuel AguaCheckerSourceData0000
    state tier key j d values final Obs T Layout Probe checker_sort_push_complete_lookup Run).
Qed.
Print Assumptions checker_sort_push_preserves_levels.
'''
    for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'true')]:
        text += f'''Theorem checker_succ_push_denotes_{case} N names graph fuel state key child j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) {on}
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W {tier}) (fnvWord key) key=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "succ_push" [W {tier};key;j] state=Ok (values,final) ->
  exists i, values=[i] /\\ locals final=locals state /\\
    LevelConstructed (succAfter graph (heap state) {on} key) /\\
    LevelObserved (succAfter graph (heap state) {on} key) (heap final) /\\
    LevelDenotes N names (succAfter graph (heap state) {on} key)
      (makeHandle (constructorSchema CSucc) (W {tier}) i) (TreeSucc child).
Proof.
  intros Built Obs Child Store Probe Run.
  pose proof checker_succ_push_complete_lookup as Lookup.
  rewrite checker_arena_tag_table_exact in Lookup.
  exact (succ_call_denotes_{case} N names graph AguaCheckerSourceProgram "succ_push" fuel
    state key child j d values final Built Obs Child Store Probe Lookup Run).
Qed.
Print Assumptions checker_succ_push_denotes_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerSuccGraph.v').write_text(text)
    print('Generated complete literal successor denotation and sort framing.')


if __name__ == '__main__':
    main()
