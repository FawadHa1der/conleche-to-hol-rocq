(** Actual accepted window endpoints and monotone chunk ranges. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector
 ExportRoundsSegment ExportRoundsSegmentMonotone ExportRoundsWindow ExportRoundsLaterContext ExportRoundsChunkOffsets
 ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowStarts ExportRoundsWindowOrder.
Import ListNotations ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowLimits.
Theorem end_at defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 atTable(ExportRoundsWindow.cEnd W)(table A Sel)=
 atTable(stepAll(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs))(table A Sel).
Proof.
 intro Inv;pose proof(ExportRoundsWindowStarts.starts defaults width P bs W A Sel Inv(length bs)(Nat.le_refl _))as End.
 rewrite<-(count _ _ _ _ _ Inv)in End at 1.
 rewrite ExportRoundsChunkOffsets.offset_end in End;unfold ctr,ctrAt in End;cbn[ExportRoundsChunkOffsets.winCtx records start]in End;rewrite firstn_all in End.
 destruct Sel;exact End.
Qed.
Theorem cEnd defaults width P bs W:WinInv defaults width P bs W->
 ExportRoundsWindow.cEnd W=stepAll(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs).
Proof.
 intro Inv;pose proof(end_at defaults width P bs W Name Names Inv)as N;
 pose proof(end_at defaults width P bs W Level Levels Inv)as L;
 pose proof(end_at defaults width P bs W Expr Expressions Inv)as E.
 destruct(ExportRoundsWindow.cEnd W), (stepAll(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs));cbn[atTable names levels expressions table]in N,L,E;congruence.
Qed.
Theorem mono defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 ExportRoundsSegmentMonotone.Mono A(ExportRoundsLaterContext.segment A Sel W).
Proof.
 intros Inv c Inside;rewrite(ExportRoundsWindowSelect.tables_size defaults width P bs W A Sel Inv),(count _ _ _ _ _ Inv)in Inside.
 assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
 rewrite(ExportRoundsWindowStarts.starts defaults width P bs W A Sel Inv c ltac:(lia)),
  (ExportRoundsWindowStarts.starts defaults width P bs W A Sel Inv(S c)ltac:(lia)),
  (ExportRoundsChunkOffsets.successor width bs c(nth c bs[])Found).
 apply ExportRoundsCounterOrder.monotone;[apply ExportRoundsWindowOrder.increasing with(defaults:=defaults)(P:=P);exact Inv|lia].
Qed.
End ExportRoundsWindowLimits.
Print Assumptions ExportRoundsWindowLimits.cEnd.
Print Assumptions ExportRoundsWindowLimits.mono.
