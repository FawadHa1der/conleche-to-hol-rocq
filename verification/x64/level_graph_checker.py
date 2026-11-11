#!/usr/bin/env python3
"""Bind constructed level metadata to the literal sort/succ source prefixes."""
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
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name)
               for name in ['sort_push', 'succ_push']}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** Actual literal tag bytes and successful original sort/succ prefix execution
  agree with recursively interpreted constructed level graphs. *)
From ConLeche Require Import X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction
  AguaLArenaLevelMetadataEquations AguaCheckerSourceData AguaCheckerSourceProgram AguaCheckerLevelColumn {parts}.
Import X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph
  AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaLevelMetadataEquations.
Unset Implicit Arguments.
Theorem checker_arena_tag_table_exact : AguaCheckerSourceData0000=arenaTagTable.
Proof. vm_compute; reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
'''
    for name, index in indices.items():
        text += f'''Local Opaque AguaCheckerSourceFn{index:04d} checker_{name}_column_rest.
Theorem checker_{name}_constructed_column_execution N names graph fuel s r final a :
  LevelConstructed graph -> LevelObserved graph (heap s) -> LevelDenotes N names graph (locals s 1) a ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) (body AguaCheckerSourceFn{index:04d}) s=Ok (r,final) ->
  exists mid,heap mid=heap s /\\ locals mid 5=boolWord (treeHasParam N a) /\\
    (forall j,(j<5)%nat -> locals mid j=locals s j) /\\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) checker_{name}_column_rest mid=Ok (r,final).
Proof.
  intros Built Obs D Run.
  destruct (checker_{name}_column_execution fuel s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  rewrite checker_arena_tag_table_exact in Value.
  rewrite (constructed_level_hasparam N names graph (heap s) (locals s 1) a Built Obs D) in Value.
  exists mid; exact (conj Memory (conj Value (conj Frame Tail))).
Qed.
Print Assumptions checker_{name}_constructed_column_execution.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerLevelGraph.v').write_text(text)
    print('Generated exact tag-table and constructed level semantics for both actual prefixes.')


if __name__ == '__main__':
    main()
