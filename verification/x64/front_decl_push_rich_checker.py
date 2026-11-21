#!/usr/bin/env python3
"""Read the rich ordinary declaration back from the actual final allocated row."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry AguaLFrontDeclMemoryFrame
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontDeclRowMeaning AguaLFrontDeclRowFrame
 AguaCheckerSourceProgram AguaCheckerFrontDeclPush.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry AguaLFrontDeclMemoryFrame
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontDeclRowMeaning AguaLFrontDeclRowFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_decl_push_rich names levels lists graph persistent scratch fuel s fields returned final declaration
 handles nameHandles levelHandles raw:
 List.length fields=8%nat->ParamReady(heap s)->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 DeclarationWordsMeaning levels(heap s)fields declaration->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"fields s=Ok(returned,final)->
 locals final=locals s/\ParamReady(heap final)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 exists count,ld64(heap s)(tier0 67)(W 0)=Ok count/\U count<1152921504606846976/\
 readWord(heap final)(tier0 67)(W 0)=add count(W 1)/\DeclarationRowMeaning levels(heap final)count declaration/\
 (forall old field,U old<U count->0<=field<8->
 readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
Proof.
 intros Length Ready State Meaning Run.
 destruct fields as[|kind[|name[|ps[|pc[|ty[|value[|hint[|height rest]]]]]]]];cbn[List.length]in Length;try discriminate.
 destruct rest;[|cbn[List.length]in Length;discriminate].
 destruct(checker_decl_push_storage fuel s kind name ps pc ty value hint height returned final Run)
 as[Returned[Locals[count[Count[Small[Header[Fields[Old Frame]]]]]]]].
 pose proof(checker_decl_push_source_state fuel s kind name ps pc ty value hint height returned final
 names levels lists graph persistent scratch handles nameHandles levelHandles raw State Run)as State'.
 destruct(decl_push_success AguaCheckerSourceProgram fuel "decl_push" s kind name ps pc ty value hint height returned final
 checker_decl_push_lookup Run)as[_[_[index[_[_[_[_ Heap]]]]]]].
 assert(Array:words(heap final)(tier0 68)=words(heap s)(tier0 68)).
 { rewrite Heap;apply decl_push_other;discriminate. }
 split;[exact Locals|split;[apply param_ready_array with(m:=heap s);assumption|split;[exact State'|]]].
 exists count;split;[exact Count|split;[exact Small|split;[exact Header|split;[|exact Old]]]].
 eapply declaration_row_meaning with(values:=[kind;name;ps;pc;ty;value;hint;height]);[reflexivity| |].
 - intros field Bound;rewrite(Fields(Z.of_nat field))by lia;rewrite Nat2Z.id;reflexivity.
 - eapply declaration_words_frame;[exact State|exact State'|exact Array|exact Meaning].
Qed.
Print Assumptions checker_decl_push_rich.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontDeclPushRich.v').write_text(TEXT)
    print('Generated actual final declaration row physical readback and arena preservation.')
if __name__=='__main__':main()
