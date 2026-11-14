(** Actual Fast chunk control preserves valid reconstructed names and admits
    only source diagnostics. Scanner failures and the driver's separate
    progress guard remain distinguished from reconstruction failures. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ScanCursorResult
 ScanFastLine ScanFastNewline ScanFastDisplayValidity ScanAllStringValidity
 ExportReconstructionErrors ExportNameValidity ExportFastDriver ExportFastChunks.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportFastInvariant.
Inductive Allowed:ExportLocated.Failure->Prop:=
 |scanner:forall b i number tag position,Allowed(ExportFastDriver.scanError b i number tag position)
 |reconstruction:forall number reason,ExportReconstructionErrors.Allowed reason->
   Allowed(ExportLocated.Located number None reason)
 |progress:forall number tail,Allowed(ExportLocated.Located number None(ExportC.ScanFailure noProgress tail))
 |size:Allowed ExportLocated.SizeFailure.
Definition Good{A}(P:A->Prop)(result:ExportLocated.Result A):Prop:=match result with
 |inl reason=>Allowed reason|inr value=>P value end.
Definition FeedState(result:StateD*nat*nat):Prop:=ExportNameValidity.validState(fst(fst result)).
Lemma apply_record:forall st number record,ExportNameValidity.validState st->
 ScanAllStringValidity.record record->
 Good ExportNameValidity.validState(ExportFastDriver.applyRecord st number record).
Proof.
 intros st number record State Record;unfold ExportFastDriver.applyRecord.
 pose proof(ExportReconstructionErrors.apply_line st record Record)as Safe.
 destruct(ExportC.applyLine st record)as[reason|next]eqn:Applied.
 - apply reconstruction;exact Safe.
 - eapply ExportNameValidity.apply_line;[exact State|exact Record|exact Applied].
Qed.
Lemma final_line:forall width st b i number,length b<width->Forall(fun c=>c<256)b->
 ExportNameValidity.validState st->
 Good ExportNameValidity.validState(ExportFastDriver.applyFinalLine width st b i number).
Proof.
 intros width st b i number Size Bytes State;unfold ExportFastDriver.applyFinalLine.
 destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position]eqn:Scanned.
 - apply apply_record;[exact State|eapply ScanFastDisplayValidity.line;eassumption].
 - apply scanner.
Qed.
Lemma feed:forall fuel width st b i number,length b<width->Forall(fun c=>c<256)b->
 ExportNameValidity.validState st->Good FeedState(ExportFastDriver.feedFuel width fuel st b i number).
Proof.
 induction fuel as[|fuel IH];intros width st b i number Size Bytes State;cbn[ExportFastDriver.feedFuel].
 - exact State.
 - destruct(i<?length b);[|exact State].
   destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position]eqn:Scanned.
   + destruct(j=?0);[exact State|].
     pose proof(apply_record st(S number)record State
       (ScanFastDisplayValidity.line width b i record j Size Bytes Scanned))as Applied.
     destruct(ExportFastDriver.applyRecord st(S number)record)as[reason|next];[exact Applied|].
     destruct(i<?j);[apply IH;assumption|apply progress].
   + destruct(ScanFastNewline.newlineFrom width b i);[apply scanner|exact State].
Qed.
Lemma feed_chunk:forall width st b i number,length b<width->Forall(fun c=>c<256)b->
 ExportNameValidity.validState st->Good FeedState(ExportFastDriver.feedChunk width st b i number).
Proof. intros;apply feed;assumption. Qed.
Lemma finish_chunk:forall width b result,length b<width->Forall(fun c=>c<256)b->
 Good FeedState result->Good ExportNameValidity.validState(ExportFastDriver.finishChunk width b result).
Proof.
 intros width b[reason|[[st number]tail]]Size Bytes GoodResult;[exact GoodResult|].
 cbn[ExportFastDriver.finishChunk];destruct(tail<?length b);[apply final_line;assumption|exact GoodResult].
Qed.
Theorem bytes:forall width b,Forall(fun c=>c<256)b->
 Good ExportNameValidity.validState(ExportFastDriver.parseBytesAt width b).
Proof.
 intros width b Bytes;unfold ExportFastDriver.parseBytesAt;destruct(width<=?length b)eqn:Guard.
 - apply size.
 - apply Nat.leb_gt in Guard;apply finish_chunk;[exact Guard|exact Bytes|].
   apply feed_chunk;[exact Guard|exact Bytes|apply ExportNameValidity.initial].
Qed.
Lemma finish:forall width st carry number,length carry<width->Forall(fun c=>c<256)carry->
 ExportNameValidity.validState st->Good ExportNameValidity.validState(ExportFastDriver.chunkFinish width st carry number).
Proof. intros width st[|c carry]number Size Bytes State;[exact State|apply final_line;assumption]. Qed.
Theorem chunks:forall input width st carry number total,total<width->length carry<=total->
 Forall(fun c=>c<256)(carry++concatBytes input)->ExportNameValidity.validState st->
 Good ExportNameValidity.validState(ExportFastDriver.chunks width st carry number total input).
Proof.
 induction input as[|buffer rest IH];intros width st carry number total Total Carry Bytes State.
 - cbn[concatBytes]in Bytes;rewrite app_nil_r in Bytes;apply finish;auto;lia.
 - cbn[concatBytes]in Bytes;apply Forall_app in Bytes as[CarryBytes RemainingBytes].
   apply Forall_app in RemainingBytes as[BufferBytes RestBytes].
   cbn[ExportFastDriver.chunks];unfold ExportFastDriver.chunkStep;rewrite ExportFastChunks.carried_buffer.
   destruct(width<=?total+length buffer)eqn:Guard;[apply size|].
   apply Nat.leb_gt in Guard.
   assert(BufferSize:length(carry++buffer)<width)by(rewrite length_app;lia).
   assert(AllBytes:Forall(fun c=>c<256)(carry++buffer))by(apply Forall_app;split;assumption).
   pose proof(feed_chunk width st(carry++buffer)0 number BufferSize AllBytes State)as Fed.
   destruct(ExportFastDriver.feedChunk width st(carry++buffer)0 number)as[reason|[[next lineNo]tail]];[exact Fed|].
   apply IH;[exact Guard|rewrite length_skipn,length_app;lia| |exact Fed].
   apply Forall_app;split;[apply ExportFastChunks.bytes_skip;exact AllBytes|exact RestBytes].
Qed.
Theorem parsed_chunks:forall width input,0<width->Forall(fun c=>c<256)(concatBytes input)->
 Good ExportNameValidity.validState(ExportFastDriver.parseChunksAt width input).
Proof. intros width input Width Bytes;apply chunks;auto;try lia;apply ExportNameValidity.initial. Qed.
Theorem names:forall input st,Forall(fun c=>c<256)(concatBytes input)->
 ExportFastDriver.parseChunks input=inr st->ExportNameValidity.validState st.
Proof.
 intros input st Bytes Run;pose proof(parsed_chunks ExportLocated.addressSpace input ExportLocated.address_positive Bytes)as GoodResult.
 change(Good ExportNameValidity.validState(ExportFastDriver.parseChunks input))in GoodResult.
 rewrite Run in GoodResult;exact GoodResult.
Qed.
Theorem failure:forall input reason,Forall(fun c=>c<256)(concatBytes input)->
 ExportFastDriver.parseChunks input=inl reason->Allowed reason.
Proof.
 intros input reason Bytes Run;pose proof(parsed_chunks ExportLocated.addressSpace input ExportLocated.address_positive Bytes)as GoodResult.
 change(Good ExportNameValidity.validState(ExportFastDriver.parseChunks input))in GoodResult.
 rewrite Run in GoodResult;exact GoodResult.
Qed.
Theorem no_invalid_string:forall number column,
 ~Allowed(ExportLocated.Located number column(ExportC.ParseFailure ExportC.InvalidStringLiteral)).
Proof. intros number column Impossible;inversion Impossible;subst;contradiction. Qed.
End ExportFastInvariant.
Print Assumptions ExportFastInvariant.names.
Print Assumptions ExportFastInvariant.failure.
Print Assumptions ExportFastInvariant.no_invalid_string.
