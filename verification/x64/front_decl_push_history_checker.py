#!/usr/bin/env python3
"""Prove actual declaration append preserves every prior live row and increments the header without wrapping."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet AguaLFrontTenSourceState
 AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning
 AguaLFrontDeclRowLifetime AguaLFrontDeclLiveFrame AguaLFrontDeclArena AguaCheckerSourceProgram AguaCheckerFrontDeclPush.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet AguaLFrontTenSourceState
 AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning
 AguaLFrontDeclRowLifetime AguaLFrontDeclLiveFrame AguaLFrontDeclArena.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_decl_push_history names levels lists graph persistent scratch fuel s fields returned final
 handles nameHandles levelHandles raw:
 List.length fields=8%nat->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"fields s=Ok(returned,final)->
 DeclarationRowsPreserved levels(heap s)(heap final)/\U(declarationCount(heap final))=U(declarationCount(heap s))+1.
Proof.
 intros Length State Run.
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
 - intros old declaration Older Meaning;unfold declarationCount in Older;rewrite Original in Older.
   assert(Row:declarationRow(heap final)old=declarationRow(heap s)old).
   { unfold declarationRow;apply map_ext_in;intros field InField;apply in_seq in InField;apply Old;[exact Older|lia]. }
   unfold LiveDeclarationRow in *;rewrite Row.
   exact(live_declaration_words_frame names levels lists graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles raw
   (declarationRow(heap s)old)declaration State After Array Meaning).
 - unfold declarationCount;rewrite Header,Original,add_unsigned;change(U(W 1))with 1.
   apply Z.mod_small;pose proof(U_range count);unfold wordModulus;lia.
Qed.
Print Assumptions checker_decl_push_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclPushHistory.v').write_text(TEXT)
 print('Generated actual declaration append preservation of all prior live rows and exact count growth.')
if __name__=='__main__':main()
