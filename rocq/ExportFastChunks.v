(** Arbitrary chunk boundaries, including empty chunks, preserve successful
    source byte-list parsing. The total-byte guard supplies every buffer bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ScanCursorResult ScanFastLine
 ScanFastLineLocal ScanFastNewline ExportFastDriver ExportByteLines ExportFastFeed ExportFastFeedPrefix.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportFastChunks.
Lemma feed_no_newline:forall width b i st number,length b<width->Forall(fun c=>c<256)b->
 ~In 10(skipn i b)->ExportFastDriver.feedChunk width st b i number=inr(st,number,i).
Proof.
 intros width b i st number size bytes none;rewrite ExportFastDriver.feed_source.
 destruct(i<?length b);[|reflexivity].
 destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position]eqn:scanned.
 - destruct j as[|j];[reflexivity|].
   destruct(ScanFastLineLocal.complete width b i record(S j)size bytes scanned ltac:(discriminate))as[pre[input _]].
   exfalso;apply none;rewrite input;apply in_or_app;right;left;reflexivity.
 - destruct(ScanFastNewline.newlineFrom width b i)eqn:newline;[|reflexivity].
   exfalso;apply none;apply(ScanFastNewline.found width b i size);exact newline.
Qed.
Lemma finish_accepted:forall width carry st number out,length carry<width->Forall(fun c=>c<256)carry->~In 10 carry->
 (ExportFastDriver.chunkFinish width st carry number=inr out<->ExportByteLines.parseLines st carry number=inr out).
Proof.
 intros width carry st number out size bytes none.
 pose proof(ExportFastFeed.accepted width carry 0 st number out size bytes)as same.
 rewrite feed_no_newline in same by assumption;cbn[skipn]in same.
 destruct carry as[|c carry];exact same.
Qed.
Lemma carried_buffer:forall carry(buffer:Bytes),(match carry with []=>buffer|_=>carry++buffer end)=carry++buffer.
Proof. intros[|c carry]buffer;reflexivity. Qed.
Lemma bytes_skip:forall n b,Forall(fun c=>c<256)b->Forall(fun c=>c<256)(skipn n b).
Proof. induction n as[|n ih];intros[|c b]all;cbn[skipn];auto;apply ih;inversion all;assumption. Qed.
Theorem chunks_accepted:forall input width st carry number total out,
 total<width->length carry<=total->~In 10 carry->Forall(fun c=>c<256)(carry++concatBytes input)->
 (ExportFastDriver.chunks width st carry number total input=inr out<->
  total+length(concatBytes input)<width/\ExportByteLines.parseLines st(carry++concatBytes input)number=inr out).
Proof.
 induction input as[|buffer rest ih];intros width st carry number total out total_bound carry_bound none bytes.
 - cbn[concatBytes]in *;rewrite app_nil_r in bytes|-*;cbn[ExportFastDriver.chunks length].
   rewrite finish_accepted by assumption||lia;split;[intro parsed;split;[lia|assumption]|intros[_ parsed];assumption].
 - cbn[concatBytes]in bytes|-*;rewrite length_app.
   apply Forall_app in bytes as[carry_bytes remaining_bytes];apply Forall_app in remaining_bytes as[buffer_bytes rest_bytes].
   cbn[ExportFastDriver.chunks];unfold ExportFastDriver.chunkStep;rewrite carried_buffer.
   destruct(width<=?total+length buffer)eqn:guard.
   + apply Nat.leb_le in guard;split;[discriminate|intros[bound _];lia].
   + apply Nat.leb_gt in guard.
     assert(input_size:length(carry++buffer)<width)by(rewrite length_app;lia).
     assert(input_bytes:Forall(fun c=>c<256)(carry++buffer))by(apply Forall_app;split;assumption).
     pose proof(ExportFastFeedPrefix.checked width(carry++buffer)0 st number input_size input_bytes ltac:(lia))as prefix.
     destruct(ExportFastDriver.feedChunk width st(carry++buffer)0 number)as[reason|[[next lineNo]endpoint]]eqn:fed;cbn[ExportFastFeedPrefix.Behavior skipn]in prefix.
     * split;[discriminate|intros[_ parsed];exfalso;apply(prefix(concatBytes rest)out);rewrite <-app_assoc;exact parsed].
     * destruct prefix as[endpoint_lo[endpoint_hi[tail_none same]]].
       assert(tail_bound:length(skipn endpoint(carry++buffer))<=total+length buffer)by(rewrite length_skipn,length_app;lia).
       assert(next_bytes:Forall(fun c=>c<256)(skipn endpoint(carry++buffer)++concatBytes rest))by(apply Forall_app;split;[apply bytes_skip;exact input_bytes|exact rest_bytes]).
       rewrite(ih width next(skipn endpoint(carry++buffer))lineNo(total+length buffer)out guard tail_bound tail_none next_bytes).
       rewrite app_assoc,(same(concatBytes rest)out).
       split;intros[bound parsed];split;[lia|exact parsed|lia|exact parsed].
Qed.
Theorem accepted:forall width input out,0<width->Forall(fun c=>c<256)(concatBytes input)->
 (ExportFastDriver.parseChunksAt width input=inr out<->
  length(concatBytes input)<width/\ExportByteLines.parseLines StateD_init(concatBytes input)0=inr out).
Proof.
 intros width input out positive bytes;unfold ExportFastDriver.parseChunksAt.
 apply(chunks_accepted input width StateD_init[]0 0 out);auto;cbn;lia||contradiction.
Qed.
Theorem chunks_bytes:forall width input out,0<width->Forall(fun c=>c<256)(concatBytes input)->
 (ExportFastDriver.parseChunksAt width input=inr out<->ExportFastDriver.parseBytesAt width(concatBytes input)=inr out).
Proof. intros;rewrite accepted,ExportFastFeed.bytes_accepted by assumption;reflexivity. Qed.
End ExportFastChunks.
Print Assumptions ExportFastChunks.accepted.
Print Assumptions ExportFastChunks.chunks_bytes.
