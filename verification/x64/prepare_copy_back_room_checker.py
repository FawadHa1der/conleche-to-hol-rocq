#!/usr/bin/env python3
"""Derive copy-back table capacity from the original successful terminal writes."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepCopy AguaLPrepBack AguaLPrepBackRoom
 AguaLPrepCopyFrame AguaLPrepBackFrame AguaLPrepCopyGeometry AguaLPrepBackSource AguaLPrepCopyBackSource
 AguaLRuntimeSelectedReturn AguaCheckerPrepRecordCopy AguaCheckerPrepCopy AguaCheckerPrepareCopyBack AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepCopy AguaLPrepBack AguaLPrepCopyGeometry AguaLPrepBackSource AguaLPrepCopyBackSource AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul prepCopyMemory prepBackMemory.
Theorem checker_prep_back_capacity fuel buffer count s values final:
 1+8*U count<wordModulus->bound(W 0)(words(heap s)(tier0 67))=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_back"[buffer;count;W 0]s=Ok(values,final)->
 BackWorkspace(heap s)count.
Proof.
 intros Small Header Run;split;[exact Small|].
 destruct(Z.eq_dec(U count)0)as[Zero|Positive].
 - unfold bound in Header;apply Z.ltb_lt in Header;rewrite(proj1 constants)in Header;rewrite Zero;lia.
 - assert(Last:U(sub count(W 1))=U count-1).
   { rewrite sub_unsigned,(proj1(proj2 constants));apply Z.mod_small;pose proof(U_range count);lia. }
   pose proof(AguaLPrepBackRoom.room AguaCheckerSourceProgram fuel "prep_back" "prep_back_rec"(W 8)buffer count(W 0)s values final
    (sub count(W 1))(W 7)checker_prep_back_lookup checker_prep_back_rec_lookup Run
    ltac:(rewrite(proj1 constants),Last;pose proof(U_range count);lia)ltac:(rewrite !U_W;reflexivity))as Room.
   unfold bound in Room;apply Z.ltb_lt in Room.
   change(U(add(recordBase(W 1)(sub count(W 1)))(W 7))<Z.of_nat(List.length(words(heap s)(tier0 67))))in Room.
   rewrite(record_field_unsigned(W 1)(sub count(W 1))7 count ltac:(rewrite Last;lia)ltac:(lia)
     ltac:(rewrite(proj1(proj2 constants));exact Small)),(proj1(proj2 constants)),Last in Room;lia.
Qed.
Theorem checker_prepare_copy_back_capacity fuel s out count buffer signal final:
 locals s 2%nat=out->locals s 5%nat=count->locals s 6%nat=buffer->1+8*U count<wordModulus->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareCopyBack s=Ok(signal,final)->
 BackWorkspace(heap s)count.
Proof.
 intros Out Count Buffer Small Run.
 destruct(checker_prepare_copy_back_execution fuel s out count buffer signal final Out Count Buffer Run)as[_[_ Header]].
 unfold publishedMemory,copiedMemory,bound in Header;rewrite AguaLPrepBackFrame.sizes,AguaLPrepCopyFrame.sizes in Header.
 rewrite checker_prepare_copy_back_definition in Run.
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
 assert(CopiedSize:List.length(words(heap(setLoc copied 4(W 0)))(tier0 67))=List.length(words(heap s)(tier0 67))).
 { rewrite Copied;cbn[heap setLoc];apply AguaLPrepCopyFrame.sizes. }
 pose proof(checker_prep_back_capacity fuel buffer count(setLoc copied 4(W 0))backValues published Small
   ltac:(unfold bound;rewrite CopiedSize;exact Header)Back)as Capacity.
 destruct Capacity as[_ Capacity];split;[exact Small|rewrite CopiedSize in Capacity;exact Capacity].
Qed.
Print Assumptions checker_prepare_copy_back_capacity.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareCopyBackRoom.v').write_text(text)
 print('Generated table-capacity bound from original successful copy-back writes.')
if __name__=='__main__':main()
