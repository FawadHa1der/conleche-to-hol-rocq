(** Accepted window starts are the exact counters at every original chunk boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector
 ExportRoundsKeys ExportRoundsBuilder ExportRoundsSegment ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext
 ExportRoundsLineKeys ExportRoundsChunkOffsets ExportRoundsStarts ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Import ListNotations ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowStarts.
Theorem starts defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->forall c,c<=length bs->
 nth c(ExportRoundsSegment.starts(ExportRoundsLaterContext.segment A Sel W))0=
 atTable(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c))(table A Sel).
Proof.
 intro Inv;set(seg:=ExportRoundsLaterContext.segment A Sel W);set(G:=ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs).
 assert(Count:length(ExportRoundsSegment.keys seg)=length bs).
 {unfold seg;rewrite(ExportRoundsWindowSelect.keys_size defaults width P bs W A Sel Inv);exact(count _ _ _ _ _ Inv). }
 assert(Starts:forall c,c<=length bs->nth c(ExportRoundsSegment.starts seg)0=
   ExportRoundsStarts.spec(ExportRoundsSegment.keys seg)(atTable(ExportRoundsWindow.c0 W)(table A Sel))c).
 {intros c Bound;unfold seg;rewrite(ExportRoundsWindowSelect.starts defaults width P bs W A Sel Inv);apply ExportRoundsStarts.starts_at;change(c<=length(ExportRoundsSegment.keys seg));rewrite Count;exact Bound. }
 induction c as[|c IH];intro Bound.
 - rewrite Starts by lia;reflexivity.
 - assert(Inside:c<length bs)by lia.
   assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
   pose proof(ExportRoundsWindowSelect.table_at defaults width P bs W A Sel c(nth c bs[])Inv Found)as[Tab Key].
   pose proof(ExportRoundsWindowSelect.strong defaults width P bs W A Sel c(nth c bs[])Inv Found)as[I Rest].
   rewrite Starts by exact Bound;rewrite(ExportRoundsStarts.spec_step _ _ c _ Key).
   fold seg;rewrite<-(Starts c ltac:(lia)),IH by lia.
   pose proof(ExportRoundsChunkOffsets.embedded width P(ExportRoundsWindow.c0 W)bs c(nth c bs[])Found)as Embed.
   pose proof(ExportRoundsLineKeys.counter A _ P(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.recsOf width(nth c bs[]))
    (table A Sel)G(ExportRoundsChunkOffsets.chunkOff width bs c)
    (atTable(ctr G(ExportRoundsChunkOffsets.chunkOff width bs c))(table A Sel))
    (length(ExportRoundsChunkOffsets.recsOf width(nth c bs[])))I Embed eq_refl(Nat.le_refl _))as Counter.
   rewrite firstn_all in Counter.
   pose proof(proj1(ExportRoundsBuilder.key_rep A _ _ I))as KeyCount;rewrite<-KeyCount in Counter.
   rewrite(ExportRoundsChunkOffsets.successor width bs c(nth c bs[])Found);exact Counter.
Qed.
End ExportRoundsWindowStarts.
Print Assumptions ExportRoundsWindowStarts.starts.
