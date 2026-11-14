(** Whole-byte and chunked actual parsing have identical diagnostic output
    bytes below the source size bound, including every failure branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportC ExportLocated ExportFastDriver ExportFailureObservation ExportFastOutcome DisplayFailureMessages ExportByteDiagnostic.
Unset Implicit Arguments.
Module ExportByteObservations.
Definition result{A}(r:ExportLocated.Result A):(option(list nat)+A)%type:=match r with
 |inl reason=>inl(ExportByteDiagnostic.show reason)|inr value=>inr value end.
Lemma failure reason:ExportByteDiagnostic.show(ExportFailureObservation.failure reason)=ExportByteDiagnostic.show reason.
Proof. destruct reason as[number column[p|p|p|tag rest]|];reflexivity. Qed.
Lemma erased_result A(r:ExportLocated.Result A):result(ExportFailureObservation.result r)=result r.
Proof. destruct r;[unfold result;cbn[ExportFailureObservation.result];rewrite failure|];reflexivity. Qed.
Theorem chunks_bytes width input:List.length(concatBytes input)<width->Forall(fun c=>c<256)(concatBytes input)->
 result(ExportFastDriver.parseChunksAt width input)=result(ExportFastDriver.parseBytesAt width(concatBytes input)).
Proof.
 intros Size Bytes;rewrite <-(erased_result _ (ExportFastDriver.parseChunksAt width input)),
 <-(erased_result _ (ExportFastDriver.parseBytesAt width(concatBytes input))).
 rewrite ExportFastOutcome.chunks_bytes by assumption;reflexivity.
Qed.
Theorem error_output width input chunkError byteError:
 List.length(concatBytes input)<width->Forall(fun c=>c<256)(concatBytes input)->
 ExportFastDriver.parseChunksAt width input=inl chunkError->
 ExportFastDriver.parseBytesAt width(concatBytes input)=inl byteError->
 ExportByteDiagnostic.show chunkError=ExportByteDiagnostic.show byteError.
Proof.
 intros Size Bytes Chunk Whole;pose proof(chunks_bytes width input Size Bytes)as Equal.
 rewrite Chunk,Whole in Equal;injection Equal;trivial.
Qed.
End ExportByteObservations.
Print Assumptions ExportByteObservations.chunks_bytes.
