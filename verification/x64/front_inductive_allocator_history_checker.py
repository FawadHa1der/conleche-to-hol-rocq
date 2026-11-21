#!/usr/bin/env python3
"""Preserve every source graph and old live declaration through actual dind_alloc."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontDeclMemoryFrame AguaLFrontDeclSourceState
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontDeclRowLifetime AguaLFrontDeclArena AguaCheckerSourceProgram AguaCheckerFrontInductiveAllocator.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontDeclMemoryFrame AguaLFrontDeclSourceState
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontDeclRowLifetime AguaLFrontDeclArena.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub.
Theorem checker_inductive_alloc_history names levels lists graph persistent scratch fuel s size returned final
 handles nameHandles levelHandles raw declarations:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 DeclarationArena levels(heap s)declarations->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"dind_alloc"[size]s=Ok(returned,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 DeclarationArena levels(heap final)declarations/\ParamReady(heap final)/\
 (forall a,AguaL.bytes(heap final)a=AguaL.bytes(heap s)a)/\(forall a,globals(heap final)a=globals(heap s)a).
Proof.
 intros Ready State[Count Rows]Run.
 destruct(checker_inductive_alloc_ready fuel s size returned final Ready Run)
 as(Locals & base & Returned & Base & Header & AfterReady & Frame & Arrays & Prefix).
 assert(After:TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try apply(param_decl_frame _ _ Frame);reflexivity. }
 assert(Array:words(heap final)(tier0 67)=words(heap s)(tier0 67))by(apply Arrays;discriminate).
 split;[exact After|split;[split|split;[exact AfterReady|split;[apply(param_bytes _ _ Frame)|apply(param_globals _ _ Frame)]]]].
 - unfold declarationCount,readWord in *;rewrite Array;exact Count.
 - intros index declaration Read.
   eapply declaration_rows_parameter_growth;try exact State;try exact After;try exact Ready;try exact Prefix;try exact Array.
   + rewrite Header;pose proof(U_range size);lia.
   + apply Rows;exact Read.
Qed.
Print Assumptions checker_inductive_alloc_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveAllocatorHistory.v').write_text(TEXT)
 print('Generated actual inductive allocator full source-state and old-declaration lifetime preservation.')
if __name__=='__main__':main()
