#!/usr/bin/env python3
"""Bind the complete literal zero intern function to exact graph/Syntax semantics."""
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
    text = '(** Complete literal intern_zero produces exactly Syntax.LZero and retains\n    its constructed physical graph and complete aligned nullary store. *)\nFrom Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke AguaLArenaZeroInternSyntax AguaCheckerSourceProgram AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.\nImport ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke AguaLArenaZeroInternSyntax.\nOpen Scope string_scope.\nUnset Implicit Arguments.\nLocal Opaque AguaCheckerSourceProgram.\nTheorem checker_intern_zero_semantic N names graph fuel state on values final :\n  LevelConstructed graph -> LevelObserved graph (heap state) ->\n  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on\n    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->\n  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_zero" [] state=Ok (values,final) ->\n  locals final=locals state /\\ exists value,values=[value] /\\ ZeroPost N names graph value (heap final).\nProof.\n  intros Built Obs Store Run.\n  exact (zero_intern_invoke N names graph AguaCheckerSourceProgram fuel "intern_zero" "zero_find" "zero_push"\n    checker_zero_push_growth state on values final Built Obs Store\n    checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run).\nQed.\nPrint Assumptions checker_intern_zero_semantic.\nTheorem checker_intern_zero_syntax names graph fuel state on values final :\n  LevelConstructed graph -> LevelObserved graph (heap state) ->\n  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on\n    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->\n  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_zero" [] state=Ok (values,final) ->\n  locals final=locals state /\\ exists value graph\',values=[value] /\\ LevelViewsExtend graph graph\' /\\\n    LevelConstructed graph\' /\\ LevelObserved graph\' (heap final) /\\\n    NullaryStore unit word LevelKind (constructorSchema CZero) (heap final) (levelScratchOpen graph\')\n      (zeroRows (persistentLevels graph\')) (zeroRows (scratchLevels graph\')) /\\\n    denoteSyntaxLevel names graph\' 1 value=Some Syntax.LZero /\\\n    levelHasParam arenaTagTable (heap final) value=W 0.\nProof.\n  intros Built Obs Store Run.\n  exact (zero_intern_syntax names graph AguaCheckerSourceProgram fuel "intern_zero" "zero_find" "zero_push"\n    checker_zero_push_growth state on values final Built Obs Store\n    checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run).\nQed.\nPrint Assumptions checker_intern_zero_syntax.\n'
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerZeroInternGraph.v').write_text(text)
    print('Generated complete literal zero intern graph and exact Syntax denotation.')


if __name__ == '__main__':
    main()
