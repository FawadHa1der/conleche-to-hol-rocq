#!/usr/bin/env python3
"""Derive the empty full declaration arena from the real zero loader and actual front_init."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLPresizeTables AguaLArenaMemory AguaLArenaInitialStore
 AguaLFrontDeclArena AguaCheckerTable AguaCheckerSourceProgram AguaCheckerFrontDeclarationArrayFrame.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLPresizeTables AguaLArenaMemory AguaLArenaInitialStore AguaLFrontDeclArena.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque checkerTable AguaCheckerSourceProgram exec invoke U W.
Theorem checker_front_initialized_declaration_arena input pins mode value saved fuel returned final levels:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 DeclarationArena levels(heap final)[].
Proof.
 intro Run.
 destruct(checker_declaration_arrays_frame "front_init" fuel[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)returned final
 checker_declaration_front_init_frame_member Run)as[Rows Params].
 assert(Zero:declarationCount(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)=W 0).
 { unfold declarationCount;apply presized_read_untouched;simpl;intuition discriminate. }
 apply declaration_arena_empty;unfold declarationCount,readWord in *;rewrite Rows;exact Zero.
Qed.
Print Assumptions checker_front_initialized_declaration_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInitializedDeclarationArena.v').write_text(TEXT)
 print('Generated full empty declaration arena from original loaded heap and actual front_init.')
if __name__=='__main__':main()
