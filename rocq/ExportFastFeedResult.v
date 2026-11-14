(** Full results of feed followed by finalization agree with the source-shaped
    byte parser on the same buffer, including the exact relative error cursor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ScanCursor ScanCursorResult
 ScanCursorLineForward ScanFastLine ScanFastNewline ScanFastLineLocal ScanFastErrorPosition ExportFastDriver ExportByteLines.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportFastFeedResult.
Theorem checked:forall width b i st number,
 length b<width->Forall(fun c=>c<256)b->
 ExportFastDriver.finishChunk width b(ExportFastDriver.feedChunk width st b i number)=
  ExportByteLines.parseLines st(skipn i b)number.
Proof.
 assert(bounded:forall measure width b i st number,
 length b-i<measure->length b<width->Forall(fun c=>c<256)b->
 ExportFastDriver.finishChunk width b(ExportFastDriver.feedChunk width st b i number)=
  ExportByteLines.parseLines st(skipn i b)number).
 { intro measure;induction measure as[|measure ih];intros width b i st number enough size bytes;[lia|].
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
         -- cbn[ExportFastDriver.finishChunk];reflexivity.
         -- rewrite advance;apply ih;lia||assumption.
     + cbn[ScanCursorLineForward.eraseLine]in reading;rewrite <-reading.
       destruct(ScanFastNewline.newlineFrom width b i);cbn[ExportFastDriver.finishChunk].
       * unfold ExportFastDriver.scanError,ExportByteLines.scanError;rewrite(ScanFastErrorPosition.relative width b i tag position size bytes ltac:(apply Nat.ltb_lt in inside;lia)scanned);reflexivity.
       * rewrite inside;unfold ExportFastDriver.applyFinalLine;rewrite scanned.
         unfold ExportFastDriver.scanError,ExportByteLines.scanError;rewrite(ScanFastErrorPosition.relative width b i tag position size bytes ltac:(apply Nat.ltb_lt in inside;lia)scanned);reflexivity.
   - apply Nat.ltb_ge in inside.
     rewrite ScanCursor.suffix_end by assumption;cbn[Scan.naiveLine ExportFastDriver.applyRecord ExportC.applyLine].
     cbn[ExportFastDriver.finishChunk];assert(outside:(i<?length b)=false)by(apply Nat.ltb_ge;assumption);rewrite outside;reflexivity. }
 intros width b i st number size bytes;apply(bounded(S(length b-i)));auto;lia.
Qed.
Theorem bytes:forall width b,Forall(fun c=>c<256)b->
 ExportFastDriver.parseBytesAt width b=
 if width<=?length b then inl ExportLocated.SizeFailure else ExportByteLines.parseLines StateD_init b 0.
Proof.
 intros width b Bytes;unfold ExportFastDriver.parseBytesAt;destruct(width<=?length b)eqn:Guard;[reflexivity|].
 apply Nat.leb_gt in Guard;rewrite checked by assumption;reflexivity.
Qed.
End ExportFastFeedResult.
Print Assumptions ExportFastFeedResult.checked.
Print Assumptions ExportFastFeedResult.bytes.
