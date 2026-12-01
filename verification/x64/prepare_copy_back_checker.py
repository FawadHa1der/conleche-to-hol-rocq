#!/usr/bin/env python3
"""Derive exact row publication from the original terminal preparation sequence."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);body=next(f[3]for f in functions if f[0]=='prepare_prelude')
 for _ in range(11):
  if body[0]!='seq':raise ValueError('original preparation tail changed')
  body=body[2]
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLPrepCopy AguaLPrepBack AguaLPrepCopyGeometry AguaLPrepBackSource AguaLPrepCopyBackSource AguaLFrontDeclPushGeometry
 AguaLRuntimeSelectedReturn AguaCheckerPrepCopy AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaWriteRecordValue AguaLPrepCopy AguaLPrepBack
 AguaLPrepCopyGeometry AguaLPrepBackSource AguaLPrepCopyBackSource AguaLFrontDeclPushGeometry AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerPrepareCopyBack:=BODY.
Theorem checker_prepare_copy_back_definition:checkerPrepareCopyBack=
 Seq(Call[4%nat]"prep_copy"[Var 2;Var 5;Var 6;Const(W 0)])
 (Seq(Call[4%nat]"prep_back"[Var 6;Var 5;Const(W 0)])
 (Seq(St64 67(Const(W 0))(Var 5))(Return[Const(W 0)]))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W prepCopyMemory prepBackMemory.
Theorem checker_prepare_copy_back_execution fuel s out count buffer signal final:
 locals s 2%nat=out->locals s 5%nat=count->locals s 6%nat=buffer->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareCopyBack s=Ok(signal,final)->
 signal=Returned[W 0]/\heap final=set64(publishedMemory(heap s)out buffer count)(tier0 67)(W 0)count/\
 bound(W 0)(words(publishedMemory(heap s)out buffer count)(tier0 67))=true.
Proof.
 intros Out Count Buffer Run;rewrite checker_prepare_copy_back_definition in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[4%nat]"prep_copy"
 [Var 2;Var 5;Var 6;Const(W 0)]_ s[out;count;buffer;W 0]signal final
 ltac:(cbn[evalArgs evalE bind];rewrite Out,Count,Buffer;reflexivity)Run)as(copyValues & copied & Copy & Tail).
 destruct(checker_prep_copy fuel out count buffer(W 0)s copyValues copied Copy)as[CopyValues Copied].
 subst copyValues;cbn[setLocs]in Tail.
 assert(CopiedLocals:locals copied=locals s)by(rewrite Copied;reflexivity).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[4%nat]"prep_back"
 [Var 6;Var 5;Const(W 0)]_(setLoc copied 4(W 0))[buffer;count;W 0]signal final
 ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite CopiedLocals,Count,Buffer;reflexivity)Tail)
 as(backValues & published & Back & Last).
 destruct(checker_prep_back fuel buffer count(W 0)(setLoc copied 4(W 0))backValues published Back)as[BackValues Published].
 subst backValues;cbn[setLocs]in Last.
 assert(PublishedHeap:heap published=publishedMemory(heap s)out buffer count).
 { rewrite Published,Copied;cbn[heap setLoc];rewrite(proj1 constants),Z.sub_0_r;reflexivity. }
 assert(PublishedCount:locals published 5%nat=count)by(rewrite Published;cbn[locals setLoc];rewrite CopiedLocals;exact Count).
 cbn[step evalE bind setLoc locals heap]in Last;rewrite PublishedCount,PublishedHeap in Last.
 destruct(bound(W 0)(words(publishedMemory(heap s)out buffer count)(tier0 67)))eqn:Room;cbn[bind step evalE evalArgs setHeap heap]in Last;[|discriminate].
 injection Last as Signal Final;subst signal final;cbn[heap];exact(conj eq_refl(conj eq_refl eq_refl)).
Qed.
Theorem checker_prepare_copy_back_fields fuel s out count buffer signal final:
 locals s 2%nat=out->locals s 5%nat=count->locals s 6%nat=buffer->
 CopyWorkspace(heap s)out buffer count->BackWorkspace(heap s)count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareCopyBack s=Ok(signal,final)->
 readWord(heap final)(tier0 67)(W 0)=count/\forall query field,U query<U count->0<=field<8->
 readWord(heap final)(tier0 67)(declField query field)=readWord(heap s)(tier0 67)(declField(readWord(heap s)(tier0 200)(add out query))field).
Proof.
 intros Out Count Buffer CopyGeometry BackGeometry Run.
 destruct(checker_prepare_copy_back_execution fuel s out count buffer signal final Out Count Buffer Run)as[Signal[Final Room]].
 rewrite Final;split;[apply read_word_here;exact Room|].
 intros query field Query Field;rewrite read_word_set64_index.
 - exact(AguaLPrepCopyBackSource.fields(heap s)out buffer count query field CopyGeometry BackGeometry Query Field).
 - intro Same;apply(f_equal U)in Same.
   unfold declField in Same;rewrite <-record_origin in Same.
   rewrite(record_field_unsigned(W 1)query field count Query Field ltac:(rewrite(proj1(proj2 constants));exact(proj1 BackGeometry))),
     (proj1 constants),(proj1(proj2 constants))in Same;pose proof(U_range query);lia.
Qed.
Print Assumptions checker_prepare_copy_back_fields.
'''.replace('BODY',Encoder('AguaCheckerSource',data).stmt(body))
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareCopyBack.v').write_text(text)
 print('Generated actual terminal preparation calls and exact published original record fields.')
if __name__=='__main__':main()
