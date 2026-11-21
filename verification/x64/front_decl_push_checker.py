#!/usr/bin/env python3
"""Bind declaration row readback and full arena preservation to pinned decl_push."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLFrontDeclPushExecution
 AguaLFrontDeclPushGeometry AguaLFrontDeclPushReadback AguaLFrontDeclMemoryFrame AguaLFrontDeclSourceState
 AguaLFrontTenSourceState AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLFrontDeclPushExecution
 AguaLFrontDeclPushGeometry AguaLFrontDeclPushReadback AguaLFrontDeclMemoryFrame AguaLFrontDeclSourceState AguaLFrontTenSourceState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_push_definition:AguaCheckerSourceFn@INDEX@=exactDeclPush.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_push_lookup:lookup AguaCheckerSourceProgram "decl_push"=Some exactDeclPush.
Proof. rewrite <-checker_decl_push_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul.
Theorem checker_decl_push_storage fuel s kind name ps pc ty value hint height returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"[kind;name;ps;pc;ty;value;hint;height]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists count,
 ld64(heap s)(tier0 67)(W 0)=Ok count /\U count<1152921504606846976 /\
 readWord(heap final)(tier0 67)(W 0)=add count(W 1) /\
 (forall field,0<=field<8->readWord(heap final)(tier0 67)(declField count field)=
 nth(Z.to_nat field)[kind;name;ps;pc;ty;value;hint;height](W 0)) /\
 (forall old field,U old<U count->0<=field<8->
 readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)) /\
 DeclWriteFrame(heap s)(heap final).
Proof.
 intro Run;destruct(decl_push_success AguaCheckerSourceProgram fuel "decl_push" s kind name ps pc ty value hint height returned final
 checker_decl_push_lookup Run)as[Returned[Locals[count[Count[Nonempty[Small[Room Heap]]]]]]].
 split;[exact Returned|split;[exact Locals|exists count;split;[exact Count|split;[exact Small|]]]].
 rewrite Heap;split;[apply decl_push_count;exact Nonempty|split].
 - intros field Field;apply decl_push_field;assumption.
 - split;[intros old field Older Field;apply decl_push_old_field;assumption|apply decl_push_frame].
Qed.
Theorem checker_decl_push_source_state fuel s kind name ps pc ty value hint height returned final
 names levels lists graph persistent scratch handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"[kind;name;ps;pc;ty;value;hint;height]s=Ok(returned,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st.
Proof.
 intros State Run;destruct(checker_decl_push_storage fuel s kind name ps pc ty value hint height returned final Run)
 as[_[_[count[_[_[_[_[_ Frame]]]]]]]].
 eapply decl_source_state;try exact State;try exact Frame;reflexivity.
Qed.
Print Assumptions checker_decl_push_storage.
Print Assumptions checker_decl_push_source_state.
'''

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    index = next(i for i, f in enumerate(functions) if f[0] == 'decl_push')
    text = TEXT.replace('@PART@', f'AguaCheckerSourcePart{index // 32:03d}').replace('@INDEX@', f'{index:04d}')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDeclPush.v').write_text(text)
    print('Generated exact declaration append, row readback and complete arena preservation.')

if __name__ == '__main__':
    main()
