#!/usr/bin/env python3
"""Bind complete literal max/imax interning to exact recursive graph/Syntax semantics."""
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
    text = '''(** Complete literal max/imax interning produces the exact recursive graph
  and checker Syntax constructors, preserving the aligned full packed store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaBinaryInternInvoke AguaLArenaBinaryInternSyntax
  AguaCheckerSourceProgram AguaCheckerKeyedFind AguaCheckerPairColumnPush AguaCheckerLevelGraph AguaCheckerPairLevelIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaBinaryInternInvoke AguaLArenaBinaryInternSyntax.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
'''
    for name, imax, ctor, col, pb, sb, syn in [('max','false','CMax',56,134217728,2281701376,'LMax'), ('imax','true','CIMax',57,201326592,2348810240,'LIMax')]:
        text += f'''Theorem checker_intern_{name}_semantic N names graph fuel state a b left right on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema {ctor}) {col} (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) {imax}) (binaryRows (scratchLevels graph) {imax}) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{name}" [a;b] state=Ok (values,final) ->
  locals final=locals state /\\ exists value,values=[value] /\\ BinaryPost N names {imax} graph left right value (heap final).
Proof.
  intros Built Obs A B Store Run.
  pose proof checker_{name}_push_complete_lookup as Push; rewrite checker_arena_tag_table_exact in Push.
  exact (binary_intern_invoke N names graph {imax} AguaCheckerSourceProgram fuel "intern_{name}" "{name}_find" "{name}_push"
    (W {pb}) (W {sb}) state a b left right on values final Built Obs A B
    ltac:(split; reflexivity) Store checker_{name}_find_keyed_lookup Push checker_intern_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_intern_{name}_semantic.
Theorem checker_intern_{name}_syntax names graph fuel state a b u v depthA depthB on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  denoteSyntaxLevel names graph depthA a=Some u -> denoteSyntaxLevel names graph depthB b=Some v ->
  PackedColumnStore word LevelKind (constructorSchema {ctor}) {col} (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) {imax}) (binaryRows (scratchLevels graph) {imax}) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{name}" [a;b] state=Ok (values,final) ->
  locals final=locals state /\\ exists value graph',values=[value] /\\ LevelViewsExtend graph graph' /\\
    LevelConstructed graph' /\\ LevelObserved graph' (heap final) /\\
    PackedColumnStore word LevelKind (constructorSchema {ctor}) {col} (W 0) (fun x=>x) fnvPair
      (heap final) (levelScratchOpen graph') (binaryRows (persistentLevels graph') {imax}) (binaryRows (scratchLevels graph') {imax}) /\\
    denoteSyntaxLevel names graph' (Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree u)) (treeDepth Syntax.Name (syntaxToTree v)))) value=
      Some (Syntax.{syn} u v) /\\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u || syntaxHasParam v).
Proof.
  intros Built Obs A B Store Run.
  pose proof checker_{name}_push_complete_lookup as Push; rewrite checker_arena_tag_table_exact in Push.
  exact (binary_intern_syntax names graph {imax} AguaCheckerSourceProgram fuel "intern_{name}" "{name}_find" "{name}_push"
    (W {pb}) (W {sb}) state a b u v depthA depthB on values final Built Obs A B
    ltac:(split; reflexivity) Store checker_{name}_find_keyed_lookup Push checker_intern_{name}_complete_lookup Run).
Qed.
Print Assumptions checker_intern_{name}_syntax.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerBinaryInternGraph.v').write_text(text)
    print('Generated complete literal max/imax intern graph and exact Syntax denotation.')


if __name__ == '__main__':
    main()
