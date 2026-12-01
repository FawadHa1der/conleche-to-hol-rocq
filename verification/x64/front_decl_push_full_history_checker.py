#!/usr/bin/env python3
"""Retain the unified full physical declaration history through actual decl_push."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry
 AguaLFrontInductiveMixedFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame AguaLFrontFullDeclarationArena
 AguaCheckerSourceProgram AguaCheckerFrontDeclPush.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry
 AguaLFrontInductiveMixedFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame AguaLFrontFullDeclarationArena.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_decl_push_full_history names levels lists graph persistent scratch fuel s fields returned final
 handles nameHandles levelHandles raw:
 List.length fields=8%nat->ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"fields s=Ok(returned,final)->
 FullDeclarationRowsPreserved levels(heap s)(heap final)/\U(fullDeclarationCount(heap final))=U(fullDeclarationCount(heap s))+1.
Proof.
 intros Length Ready State Run.
 destruct fields as[|kind[|name[|ps[|pc[|ty[|value[|hint[|height rest]]]]]]]];cbn[List.length]in Length;try discriminate.
 destruct rest;[|cbn[List.length]in Length;discriminate].
 destruct(checker_decl_push_storage fuel s kind name ps pc ty value hint height returned final Run)
 as(Returned & Locals & count & Count & Small & Header & Fields & Old & Frame).
 pose proof(front_id_ld64(heap s)(tier0 67)(W 0)count Count)as Original.
 pose proof(checker_decl_push_source_state fuel s kind name ps pc ty value hint height returned final
 names levels lists graph persistent scratch handles nameHandles levelHandles raw State Run)as After.
 destruct(decl_push_success AguaCheckerSourceProgram fuel "decl_push" s kind name ps pc ty value hint height returned final
 checker_decl_push_lookup Run)as(_ & _ & index & _ & _ & _ & _ & Heap).
 assert(Array:words(heap final)(tier0 68)=words(heap s)(tier0 68)).
 { rewrite Heap;apply decl_push_other;discriminate. }
 split.
 - intros old declaration Older Meaning;unfold fullDeclarationCount in Older;rewrite Original in Older.
   eapply full_declaration_row_prefix;[|exact Ready|exact(param_ready_array _ _ Array Ready)| | | |exact Meaning].
   + exact(inductive_mixed_readback names names levels levels lists lists graph graph persistent persistent scratch scratch
     (heap s)(heap final)handles handles nameHandles nameHandles levelHandles levelHandles raw raw
     State After(fun _ _ H=>H)(fun _ _ _ H=>H)(fun _ _ H=>H)(fun _ _ H=>H)).
   + intros address Bound;unfold readWord;rewrite Array;reflexivity.
   + unfold readWord;rewrite Array;lia.
   + intros field Bound;exact(Old old field Older Bound).
 - unfold fullDeclarationCount;rewrite Header,Original,add_unsigned;change(U(W 1))with 1.
   apply Z.mod_small;pose proof(U_range count);unfold wordModulus;lia.
Qed.
Print Assumptions checker_decl_push_full_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclPushFullHistory.v').write_text(TEXT)
 print('Generated actual append preservation of every complete earlier declaration.')
if __name__=='__main__':main()
