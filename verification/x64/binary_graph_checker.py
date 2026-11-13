#!/usr/bin/env python3
"""Specialize complete max/imax allocation to recursive graph semantics."""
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
    text = '''(** Complete literal max/imax pushes return recursive binary levels and
  preserve the same physically observed constructed graph and packed store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaBinaryCallDenotation
  AguaCheckerSourceProgram AguaCheckerPairColumnPush AguaCheckerLevelGraph.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaBinaryCallDenotation.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
'''
    for name, imax, ctor, col, slots in [('max_push', 'false', 'CMax', 56, 11), ('imax_push', 'true', 'CIMax', 57, 13)]:
        for case, tier, on in [('persistent', 0, 'false'), ('scratch', 1, 'true')]:
            text += f'''Theorem checker_{name}_denotes_{case} N names graph fuel state a b left right j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema {ctor}) {col} (W 0) (fun x=>x) fnvPair
    (heap state) {on} (binaryRows (persistentLevels graph) {imax}) (binaryRows (scratchLevels graph) {imax}) ->
  keyedProbe {slots} (heap state) (W {tier}) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{name}" [W {tier};a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\\ locals final=locals state /\\
    BinaryPost N names {imax} graph left right (makeHandle (constructorSchema {ctor}) (W {tier}) i) (heap final).
Proof.
  intros Built Obs A B Store Probe Run.
  pose proof checker_{name}_complete_lookup as Lookup; rewrite checker_arena_tag_table_exact in Lookup.
  exact (binary_call_denotes_{case} N names graph {imax} AguaCheckerSourceProgram "{name}" fuel
    state a b left right j d values final Built Obs A B Store Probe Lookup Run).
Qed.
Print Assumptions checker_{name}_denotes_{case}.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerBinaryGraph.v').write_text(text)
    print('Generated complete literal max/imax allocation semantics.')


if __name__ == '__main__':
    main()
