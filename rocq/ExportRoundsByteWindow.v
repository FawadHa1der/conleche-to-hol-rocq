(** Completed scans connect the proved record fold to the actual guarded
    byte-chunk driver and its exact Reached invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ExportFastDriver ExportFailureObservation ExportStreamScan
 ExportStreamStep ExportStreamReached ExportRoundsChunkOffsets.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsByteWindow.
Definition scanEnds(b:list nat)sc:=match ExportStreamScan.stop sc with
 |ExportStreamScan.Tail i=>i=?length b|_=>false end.
Definition byteOff(bs:list(list nat))k:=fold_right Nat.add 0(map (@length nat)(firstn k bs)).
Definition byteSize(bs:list(list nat)):=fold_right Nat.add 0(map (@length nat)bs).
Theorem stop b sc:scanEnds b sc=true->ExportStreamScan.stop sc=ExportStreamScan.Tail(length b).
Proof.
 unfold scanEnds;destruct(ExportStreamScan.stop sc);try discriminate;intro End;apply Nat.eqb_eq in End;subst;reflexivity.
Qed.
Theorem chunk_step width st number total b next lineNo:
 scanEnds b(ExportStreamScan.scanChunk width b)=true->total+length b<width->
 ExportStreamScan.applyList st(ExportRoundsChunkOffsets.recsOf width b)number=inr(next,lineNo)->
 ExportFastDriver.chunkStep width st[]number total b=inr(next,[],lineNo,total+length b).
Proof.
 intros End Size Run;pose proof(ExportStreamStep.chunk_step width st[]number total b)as Same.
 unfold ExportStreamStep.chunkStepS in Same.
 assert(Fits:(width<=?total+length b)=false)by(apply Nat.leb_gt;exact Size).
 rewrite Fits in Same;unfold ExportRoundsChunkOffsets.recsOf in Run;unfold ExportStreamScan.applyScanned in Same;rewrite Run,(stop b _ End)in Same.
 cbn[ExportStreamScan.finish ExportStreamStep.pack ExportFailureObservation.result]in Same;rewrite skipn_all in Same.
 destruct(ExportFastDriver.chunkStep width st[]number total b)as[err|value];[discriminate|].
 cbn[ExportFailureObservation.result]in Same;exact(eq_sym Same).
Qed.
Theorem reached width bs:forall st number total next lineNo,
 ExportStreamReached.Reached width st[]number total->
 (forall b,In b bs->scanEnds b(ExportStreamScan.scanChunk width b)=true)->total+byteSize bs<width->
 ExportStreamScan.applyList st(ExportRoundsChunkOffsets.chunkRecs width bs)number=inr(next,lineNo)->
 ExportStreamReached.Reached width next[]lineNo(total+byteSize bs).
Proof.
 induction bs as[|b bs IH];intros st number total next lineNo Reached Ends Size Run.
 - inversion Run;subst;rewrite Nat.add_0_r;exact Reached.
 - change(ExportStreamScan.applyList st(ExportRoundsChunkOffsets.recsOf width b++ExportRoundsChunkOffsets.chunkRecs width bs)number=inr(next,lineNo))in Run.
   rewrite ExportStreamScan.apply_append in Run.
   destruct(ExportStreamScan.applyList st(ExportRoundsChunkOffsets.recsOf width b)number)as[err|[mid n]]eqn:First;[discriminate|].
   assert(Step:ExportFastDriver.chunkStep width st[]number total b=inr(mid,[],n,total+length b)).
   {apply chunk_step;[apply Ends;left;reflexivity|change(total+(length b+byteSize bs)<width)in Size;lia|exact First]. }
   change(ExportStreamReached.Reached width next[]lineNo(total+(length b+byteSize bs))).
   rewrite Nat.add_assoc;apply IH with(st:=mid)(number:=n).
   + apply ExportStreamReached.step with(st:=st)(carry:=[])(number:=number)(total:=total)(buffer:=b);assumption.
   + intros x InTail;apply Ends;right;exact InTail.
   + change(total+(length b+byteSize bs)<width)in Size;lia.
   + exact Run.
Qed.
End ExportRoundsByteWindow.
Print Assumptions ExportRoundsByteWindow.reached.
