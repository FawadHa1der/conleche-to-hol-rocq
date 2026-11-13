#!/usr/bin/env python3
"""Bind the complete literal parameter intern function to exact graph/Syntax semantics."""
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
    text = '(** Complete literal intern_param produces exactly Syntax.LParam and retains\n    its constructed physical graph and complete aligned nullary store. *)\nFrom Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke AguaLArenaParamInternSyntax AguaCheckerSourceProgram AguaCheckerKeyedFind AguaCheckerWordPush AguaCheckerWordIntern.\nImport ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke AguaLArenaParamInternSyntax.\nOpen Scope string_scope.\nUnset Implicit Arguments.\nLocal Opaque AguaCheckerSourceProgram.\nTheorem checker_intern_param_semantic N names graph fuel state key named on values final :\n  LevelConstructed graph -> LevelObserved graph (heap state) ->\n  names key=Some named ->\n  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on\n    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->\n  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_param" [key] state=Ok (values,final) ->\n  locals final=locals state /\\ exists value,values=[value] /\\ ParamPost N names graph named value (heap final).\nProof.\n  intros Built Obs Name Store Run.\n  exact (param_intern_invoke N names graph AguaCheckerSourceProgram fuel "intern_param" "param_find" "param_push"\n    (W 268435456) (W 2415919104) state key named on values final Built Obs Name\n    ltac:(split; reflexivity) Store checker_param_find_keyed_lookup checker_param_push_complete_lookup\n    checker_intern_param_complete_lookup Run).\nQed.\nPrint Assumptions checker_intern_param_semantic.\nTheorem checker_intern_param_syntax names graph fuel state key named on values final :\n  LevelConstructed graph -> LevelObserved graph (heap state) -> names key=Some named ->\n  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on\n    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->\n  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_param" [key] state=Ok (values,final) ->\n  locals final=locals state /\\ exists value graph\',values=[value] /\\ LevelViewsExtend graph graph\' /\\\n    LevelConstructed graph\' /\\ LevelObserved graph\' (heap final) /\\\n    WordStore word LevelKind (constructorSchema CParam) fnvWord (heap final) (levelScratchOpen graph\')\n      (paramRows (persistentLevels graph\')) (paramRows (scratchLevels graph\')) /\\\n    denoteSyntaxLevel names graph\' 1 value=Some (Syntax.LParam named) /\\\n    levelHasParam arenaTagTable (heap final) value=W 1.\nProof.\n  intros Built Obs Name Store Run.\n  exact (param_intern_syntax names graph AguaCheckerSourceProgram fuel "intern_param" "param_find" "param_push"\n    (W 268435456) (W 2415919104) state key named on values final Built Obs Name\n    ltac:(split; reflexivity) Store checker_param_find_keyed_lookup checker_param_push_complete_lookup\n    checker_intern_param_complete_lookup Run).\nQed.\nPrint Assumptions checker_intern_param_syntax.\n'
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerParamInternGraph.v').write_text(text)
    print('Generated complete literal parameter intern graph and exact Syntax denotation.')


if __name__ == '__main__':
    main()
