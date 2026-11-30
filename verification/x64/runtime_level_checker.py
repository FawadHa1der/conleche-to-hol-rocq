#!/usr/bin/env python3
"""Bind finite runtime level meanings to original allocation and node reads."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLArenaLevelNodeGraph AguaLFrontLevelMeaning AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
 AguaLRuntimeLevelConstruction AguaLRuntimeLevelView AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLArenaLevelNodeGraph AguaLFrontLevelMeaning AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
 AguaLRuntimeLevelConstruction AguaLRuntimeLevelView.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_runtime_level_node levels fuel s handle node returned final:
 LevelStores levels(heap s)->RuntimeLevelNode levels(heap s)handle node->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_node"[handle]s=Ok(returned,final)->
 final=s/\returned=levelNodeValues node.
Proof. apply runtime_level_node_execution;exact checker_level_node_lookup. Qed.
Theorem checker_runtime_level_view levels fuel s handle value returned final:
 LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)handle value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lv_node"[handle]s=Ok(returned,final)->
 final=s/\exists left right,returned=[W(sourceLevelTag value);left;right]/\RuntimeLevelPayload levels(heap s)value left right.
Proof. apply runtime_level_view;exact checker_level_node_lookup. Qed.
Theorem checker_runtime_level_allocate fuel names levels s node value returned final:
 NameLevelState names levels(heap s)->LevelNodeMeaning levels(heap s)node value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lh_mk"(levelNodeValues node)s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle value.
Proof. apply runtime_allocate_meaning;exact checker_temporary_level_allocate_lookup. Qed.
Theorem checker_runtime_level_input levels m handle value:
 FrontLevelMeaning levels m handle value->RuntimeLevelRead levels m handle value.
Proof. apply runtime_level_from_front. Qed.
Print Assumptions checker_runtime_level_node.
Print Assumptions checker_runtime_level_view.
Print Assumptions checker_runtime_level_allocate.
Print Assumptions checker_runtime_level_input.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerRuntimeLevel.v').write_text(TEXT)
 print('Generated original runtime level allocation and node interpretation.')
if __name__=='__main__':main()
