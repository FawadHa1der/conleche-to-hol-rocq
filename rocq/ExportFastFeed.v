(** Successful source feed/finish is exactly successful byte-list parsing.
    The proof uses actual Fast results and derived cursor progress. It does not
    identify the auxiliary error suffixes of split-line and stream parsers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ScanCursor ScanCursorResult
 ScanCursorLineForward ScanFastLine ScanFastNewline ScanFastLineLocal ExportFastDriver ExportByteLines.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportFastFeed.
Theorem accepted:forall width b i st number out,
 length b<width->Forall(fun c=>c<256)b->
 (ExportFastDriver.finishChunk width b(ExportFastDriver.feedChunk width st b i number)=inr out<->
  ExportByteLines.parseLines st(skipn i b)number=inr out).
Proof.
 assert(bounded:forall measure width b i st number out,
 length b-i<measure->length b<width->Forall(fun c=>c<256)b->
 (ExportFastDriver.finishChunk width b(ExportFastDriver.feedChunk width st b i number)=inr out<->
  ExportByteLines.parseLines st(skipn i b)number=inr out)).
 { intro measure;induction measure as[|measure ih];intros width b i st number out enough size bytes;[lia|].
   rewrite ExportFastDriver.feed_source,ExportByteLines.source.
   destruct(i<?length b)eqn:inside.
   - pose proof(ScanFastLine.refines width b i size bytes)as reading.
     destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position]eqn:scanned.
     + destruct j as[|j].
       * cbn[ScanCursorLineForward.eraseLine]in reading;rewrite <-reading.
         cbn[Nat.eqb ExportFastDriver.finishChunk];rewrite inside.
         unfold ExportFastDriver.applyFinalLine;rewrite scanned;destruct(ExportFastDriver.applyRecord st(S number)record);reflexivity.
       * destruct(ScanFastLineLocal.complete width b i record(S j)size bytes scanned ltac:(discriminate))as[pre[input[none[at_end[progress end_bound]]]]].
         cbn[ScanCursorLineForward.eraseLine]in reading;rewrite <-reading.
         assert(advance:(i<?S j)=true)by(apply Nat.ltb_lt;assumption).
         assert(tail_advance:(length(skipn(S j)b)<?length(skipn i b))=true)by(apply Nat.ltb_lt;rewrite !length_skipn;lia).
         cbn[Nat.eqb];rewrite tail_advance.
         destruct(ExportFastDriver.applyRecord st(S number)record)as[reason|next]eqn:applied.
         -- cbn[ExportFastDriver.finishChunk];split;discriminate.
         -- rewrite advance;apply ih;lia||assumption.
     + cbn[ScanCursorLineForward.eraseLine]in reading;rewrite <-reading.
       destruct(ScanFastNewline.newlineFrom width b i);cbn[ExportFastDriver.finishChunk].
       * split;discriminate.
       * rewrite inside;unfold ExportFastDriver.applyFinalLine;rewrite scanned;split;discriminate.
   - apply Nat.ltb_ge in inside.
     rewrite ScanCursor.suffix_end by assumption;cbn[Scan.naiveLine ExportFastDriver.applyRecord ExportC.applyLine].
     cbn[ExportFastDriver.finishChunk];assert(outside:(i<?length b)=false)by(apply Nat.ltb_ge;assumption);rewrite outside;reflexivity. }
 intros width b i st number out size bytes;apply(bounded(S(length b-i)));auto;lia.
Qed.
Theorem bytes_accepted:forall width b out,Forall(fun c=>c<256)b->
 (ExportFastDriver.parseBytesAt width b=inr out<->
  length b<width/\ExportByteLines.parseLines StateD_init b 0=inr out).
Proof.
 intros width b out bytes;unfold ExportFastDriver.parseBytesAt.
 destruct(width<=?length b)eqn:guard.
 - apply Nat.leb_le in guard;split;[discriminate|intros[bound _];lia].
 - apply Nat.leb_gt in guard;rewrite accepted by assumption;cbn[skipn];split;auto;intros[_ success];exact success.
Qed.
End ExportFastFeed.
Print Assumptions ExportFastFeed.accepted.
Print Assumptions ExportFastFeed.bytes_accepted.
