(** Exact accepted declarations and diagnostic bytes on the concatenation of
    the coordinator trace's input chunks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportFastChunks
 ExportByteObservations ExportByteDiagnostic ExportRoundsGlobal ExportOwnerStreamInput.
Import ListNotations.
Unset Implicit Arguments.
Module ExportOwnerInputBytes.
Definition observation(parsed:ExportLocated.Result(list Declaration)):(option(list nat)+list Declaration)%type:=match parsed with
 |inl err=>inl(ExportByteDiagnostic.show err)|inr ds=>inr ds end.
Definition declarations(parsed:(option(list nat)+StateD)%type):(option(list nat)+list Declaration)%type:=match parsed with
 |inl err=>inl err|inr st=>inr(st_decls st)end.
Lemma projected parsed:observation(ExportStreamEquiv.observe parsed)=declarations(ExportByteObservations.result parsed).
Proof. destruct parsed;reflexivity. Qed.
Theorem outcome defaults width bs input parsed:
 ExportOwnerStreamInput.Runs defaults width ExportRoundsGlobal.initial bs input parsed->
 length(concatBytes input)<width->Forall(fun c=>c<256)(concatBytes input)->
 observation parsed=declarations(ExportByteObservations.result(ExportFastDriver.parseBytesAt width(concatBytes input))).
Proof.
 intros Run Size Bytes;rewrite<-(ExportOwnerStreamInput.initial defaults width bs input parsed Run),projected.
 rewrite ExportByteObservations.chunks_bytes by assumption;reflexivity.
Qed.
Theorem accepted defaults width bs input ds:
 ExportOwnerStreamInput.Runs defaults width ExportRoundsGlobal.initial bs input(inr ds)->
 0<width->Forall(fun c=>c<256)(concatBytes input)->exists st,
 ExportFastDriver.parseBytesAt width(concatBytes input)=inr st/\st_decls st=ds.
Proof.
 intros Run Positive Bytes;pose proof(ExportOwnerStreamInput.initial defaults width bs input(inr ds)Run)as Parsed.
 destruct(ExportFastDriver.parseChunksAt width input)as[err|st]eqn:Chunk;[discriminate|].
 cbn[ExportStreamEquiv.observe]in Parsed;injection Parsed as Decls;exists st;split;[|exact Decls].
 apply(ExportFastChunks.chunks_bytes width input st Positive Bytes);exact Chunk.
Qed.
End ExportOwnerInputBytes.
Print Assumptions ExportOwnerInputBytes.outcome.
Print Assumptions ExportOwnerInputBytes.accepted.
