(** Complete source-observable outcomes are independent of chunk boundaries
    below the cumulative size limit. Outside that premise, an earlier parse
    error still takes precedence over a size error in a later chunk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes ExportC ExportLocated ExportFastDriver ExportByteLines
 ExportFastChunks ExportFastFeedResult ExportFailureObservation ExportFastPrefixObservation ExportFastDiagnostic.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportFastOutcome.
Lemma finish:forall width carry st number,length carry<width->Forall(fun c=>c<256)carry->~In 10 carry->
 ExportFastDriver.chunkFinish width st carry number=ExportByteLines.parseLines st carry number.
Proof.
 intros width carry st number Size Bytes Nonewline.
 pose proof(ExportFastFeedResult.checked width carry 0 st number Size Bytes)as Same.
 rewrite ExportFastChunks.feed_no_newline in Same by assumption;cbn[skipn]in Same.
 destruct carry as[|c carry];exact Same.
Qed.
Theorem chunks:forall input width st carry number total,
 total+length(concatBytes input)<width->length carry<=total->~In 10 carry->
 Forall(fun c=>c<256)(carry++concatBytes input)->
 ExportFailureObservation.result(ExportFastDriver.chunks width st carry number total input)=
 ExportFailureObservation.result(ExportByteLines.parseLines st(carry++concatBytes input)number).
Proof.
 induction input as[|buffer rest IH];intros width st carry number total Total Carry Nonewline Bytes.
 - cbn[concatBytes]in *;rewrite app_nil_r in Bytes|-*;cbn[ExportFastDriver.chunks].
   rewrite finish by assumption||lia;reflexivity.
 - cbn[concatBytes]in Bytes,Total|-*;rewrite length_app in Total.
   apply Forall_app in Bytes as[CarryBytes RemainingBytes];apply Forall_app in RemainingBytes as[BufferBytes RestBytes].
   cbn[ExportFastDriver.chunks];unfold ExportFastDriver.chunkStep;rewrite ExportFastChunks.carried_buffer.
   assert(Guard:(width<=?total+length buffer)=false)by(apply Nat.leb_gt;lia);rewrite Guard.
   assert(BufferSize:length(carry++buffer)<width)by(rewrite length_app;lia).
   assert(AllBytes:Forall(fun c=>c<256)(carry++buffer))by(apply Forall_app;split;assumption).
   pose proof(ExportFastPrefixObservation.checked width(carry++buffer)0 st number BufferSize AllBytes ltac:(lia))as Prefix.
   destruct(ExportFastDriver.feedChunk width st(carry++buffer)0 number)as[reason|[[next lineNo]tail]]eqn:Fed;
     cbn[ExportFastPrefixObservation.Behavior skipn]in Prefix.
   + rewrite app_assoc,Prefix;reflexivity.
   + destruct Prefix as[Low[High[TailNone Same]]].
     assert(TailSize:length(skipn tail(carry++buffer))<=total+length buffer)by(rewrite length_skipn,length_app;lia).
     assert(TailBytes:Forall(fun c=>c<256)(skipn tail(carry++buffer)++concatBytes rest)).
     {apply Forall_app;split;[apply ExportFastChunks.bytes_skip;exact AllBytes|exact RestBytes]. }
     rewrite(IH width next(skipn tail(carry++buffer))lineNo(total+length buffer)ltac:(lia)TailSize TailNone TailBytes).
     rewrite app_assoc,Same;reflexivity.
Qed.
Theorem parsed_chunks:forall width input,length(concatBytes input)<width->Forall(fun c=>c<256)(concatBytes input)->
 ExportFailureObservation.result(ExportFastDriver.parseChunksAt width input)=
 ExportFailureObservation.result(ExportByteLines.parseLines StateD_init(concatBytes input)0).
Proof. intros width input Size Bytes;apply(chunks input width StateD_init[]0 0);auto;cbn;lia||contradiction. Qed.
Theorem chunks_bytes:forall width input,length(concatBytes input)<width->Forall(fun c=>c<256)(concatBytes input)->
 ExportFailureObservation.result(ExportFastDriver.parseChunksAt width input)=
 ExportFailureObservation.result(ExportFastDriver.parseBytesAt width(concatBytes input)).
Proof.
 intros width input Size Bytes;rewrite parsed_chunks,ExportFastFeedResult.bytes by assumption.
 assert(Guard:(width<=?length(concatBytes input))=false)by(apply Nat.leb_gt;assumption);rewrite Guard;reflexivity.
Qed.
Theorem error_observations:forall width input chunkError byteError,
 length(concatBytes input)<width->Forall(fun c=>c<256)(concatBytes input)->
 ExportFastDriver.parseChunksAt width input=inl chunkError->
 ExportFastDriver.parseBytesAt width(concatBytes input)=inl byteError->
 ExportFastDiagnostic.render chunkError=ExportFastDiagnostic.render byteError/\
 ExportLocated.classification chunkError=ExportLocated.classification byteError/\
 ExportLocated.position chunkError=ExportLocated.position byteError/\
 ExportFailureObservation.column chunkError=ExportFailureObservation.column byteError.
Proof.
 intros width input chunkError byteError Size Bytes Chunk Whole;pose proof(chunks_bytes width input Size Bytes)as Same.
 rewrite Chunk,Whole in Same;injection Same as Equal;apply ExportFailureObservation.observable;exact Equal.
Qed.
Theorem cumulative_guard:forall width st carry number total buffer,width<=total+length buffer->
 ExportFastDriver.chunkStep width st carry number total buffer=inl ExportLocated.SizeFailure.
Proof. intros;unfold ExportFastDriver.chunkStep;assert(Guard:(width<=?total+length buffer)=true)by(apply Nat.leb_le;assumption);rewrite Guard;reflexivity. Qed.
Theorem earlier_error:forall width st carry number total buffer rest reason,
 ExportFastDriver.chunkStep width st carry number total buffer=inl reason->
 ExportFastDriver.chunks width st carry number total(buffer::rest)=inl reason.
Proof. intros;cbn[ExportFastDriver.chunks];rewrite H;reflexivity. Qed.
End ExportFastOutcome.
Print Assumptions ExportFastOutcome.chunks_bytes.
Print Assumptions ExportFastOutcome.error_observations.
Print Assumptions ExportFastOutcome.earlier_error.
