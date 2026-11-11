#!/usr/bin/env python3
"""Bind complete successor interning to recursive graph and exact Syntax semantics."""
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
    header = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke
  AguaCheckerSourceProgram AguaCheckerKeyedFind AguaCheckerLevelColumnPush AguaCheckerLevelGraph AguaCheckerLevelIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
'''
    graph = '''(** Complete actual intern_succ denotes recursive successor in every hit/miss branch,
  preserves old views and retains the full store of the same resulting graph. *)
''' + header + '''Theorem checker_intern_succ_semantic N names graph fuel state key child on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_succ" [key] state=Ok (values,final) ->
  locals final=locals state /\\ exists value,values=[value] /\\ SuccPost N names graph child value (heap final).
Proof.
  intros Built Obs Child Store Run.
  pose proof checker_succ_push_complete_lookup as Push; rewrite checker_arena_tag_table_exact in Push.
  exact (succ_intern_invoke N names graph AguaCheckerSourceProgram fuel "intern_succ" "succ_find" "succ_push"
    (W 67108864) (W 2214592512) state key child on values final Built Obs Child
    ltac:(split; reflexivity) Store checker_succ_find_keyed_lookup Push checker_intern_succ_complete_lookup Run).
Qed.
Print Assumptions checker_intern_succ_semantic.
'''
    syntax = '''(** Complete literal successor interning produces the actual checker's LSucc
  node, with a finite decoder result, exact metadata and reusable store relation. *)
''' + header + '''From ConLeche Require Import Syntax AguaLArenaLevelGraphExtension AguaLArenaLevelDenotationProof
  AguaLArenaLevelMetadataEquations AguaLArenaLevelColumnCode AguaLArenaLevelSyntax AguaLArenaSuccInternSyntax.
Import AguaLArenaLevelGraphExtension AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations
  AguaLArenaLevelColumnCode AguaLArenaLevelSyntax AguaLArenaSuccInternSyntax.
Theorem checker_intern_succ_syntax names graph fuel state key u depth on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> denoteSyntaxLevel names graph depth key=Some u ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_succ" [key] state=Ok (values,final) ->
  locals final=locals state /\\ exists value graph',values=[value] /\\ LevelViewsExtend graph graph' /\\
    LevelConstructed graph' /\\ LevelObserved graph' (heap final) /\\
    WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap final) (levelScratchOpen graph')
      (succRows (persistentLevels graph')) (succRows (scratchLevels graph')) /\\
    denoteSyntaxLevel names graph' (Datatypes.S (treeDepth Syntax.Name (syntaxToTree u))) value=Some (Syntax.LSucc u) /\\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u).
Proof.
  intros Built Obs Read Store Run.
  pose proof checker_succ_push_complete_lookup as Push; rewrite checker_arena_tag_table_exact in Push.
  exact (succ_intern_syntax names graph AguaCheckerSourceProgram fuel "intern_succ" "succ_find" "succ_push"
    (W 67108864) (W 2214592512) state key u depth on values final Built Obs Read
    ltac:(split; reflexivity) Store checker_succ_find_keyed_lookup Push checker_intern_succ_complete_lookup Run).
Qed.
Print Assumptions checker_intern_succ_syntax.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    for name, text in [('AguaCheckerSuccInternGraph', graph), ('AguaCheckerSuccInternSyntax', syntax)]:
        (args.output / (name + '.v')).write_text(text)
    print('Generated complete literal successor intern graph and exact Syntax denotation.')


if __name__ == '__main__':
    main()
