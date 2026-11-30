#!/usr/bin/env python3
"""Bind original temporary level allocation and both node-reader branches."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLFrontLevelMeaning
 AguaLTemporaryLevelCode AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLTemporaryLevelNode AguaLArenaLevelNode
 AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelNodeGraph AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLFrontLevelMeaning
 AguaLTemporaryLevelCode AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLTemporaryLevelNode AguaLArenaLevelNode
 AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelNodeGraph.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_temporary_level_allocate_definition:AguaCheckerSourceFn@ALLOC@=exactTemporaryLevelAlloc.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_level_node_definition:AguaCheckerSourceFn@NODE@=exactLevelNode arenaTagTable.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_temporary_level_allocate_lookup:lookup AguaCheckerSourceProgram "lh_mk"=Some exactTemporaryLevelAlloc.
Proof. rewrite <-checker_temporary_level_allocate_definition;vm_compute;reflexivity. Qed.
Theorem checker_level_node_lookup:lookup AguaCheckerSourceProgram "lv_node"=Some(exactLevelNode arenaTagTable).
Proof. rewrite <-checker_level_node_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_temporary_level_allocate fuel s tag left right returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lh_mk"[tag;left;right]s=Ok(returned,final)->
 locals final=locals s/\TemporaryLevelFrame(heap s)(heap final)/\
 TemporaryLevelPrefix(heap s)(heap final)(readWord(heap s)(tier0 1)(W 192))/\
 U(readWord(heap final)(tier0 1)(W 192))=U(readWord(heap s)(tier0 1)(W 192))+3/\
 exists handle,returned=[handle]/\TemporaryLevelRecord(heap final)handle tag left right.
Proof. apply temporary_level_allocated;exact checker_temporary_level_allocate_lookup. Qed.
Theorem checker_temporary_level_node fuel s handle tag left right returned final:
 TemporaryLevelRecord(heap s)handle tag left right->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_node"[handle]s=Ok(returned,final)->
 final=s/\returned=[tag;left;right].
Proof. apply temporary_level_node with(table:=arenaTagTable);exact checker_level_node_lookup. Qed.
Theorem checker_arena_level_node levels fuel s handle level returned final:
 FrontLevelMeaning levels(heap s)handle level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_node"[handle]s=Ok(returned,final)->final=s/\
 exists left right,returned=[handleTagWord arenaTagTable handle;left;right]/\ArenaLevelPayload(heap s)handle(handleTagWord arenaTagTable handle)left right.
Proof.
 intros Meaning Run;exact(arena_level_node AguaCheckerSourceProgram fuel arenaTagTable s handle returned final checker_level_node_lookup(front_level_handle_bound _ _ _ _ Meaning)Run).
Qed.
Theorem checker_arena_level_node_graph levels fuel s handle node datum returned final:
 LevelStores levels(heap s)->levelView levels handle=Some(node,datum)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_node"[handle]s=Ok(returned,final)->
 final=s/\returned=levelNodeValues node.
Proof. apply arena_level_node_graph;exact checker_level_node_lookup. Qed.
Print Assumptions checker_temporary_level_allocate.
Print Assumptions checker_temporary_level_node.
Print Assumptions checker_arena_level_node.
Print Assumptions checker_arena_level_node_graph.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    indices = {key: next(i for i, f in enumerate(functions) if f[0] == name)
               for key, name in [('ALLOC', 'lh_mk'), ('NODE', 'lv_node')]}
    text = TEXT.replace('@PARTS@', ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({n // 32 for n in indices.values()})))
    for key, index in indices.items():
        text = text.replace('@' + key + '@', f'{index:04d}')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerTemporaryLevelNode.v').write_text(text)
    print('Generated original temporary level allocation and both node-reader branches.')

if __name__ == '__main__':
    main()
