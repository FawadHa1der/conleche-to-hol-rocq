(** Completed accepted windows discharge the exact page-publication SegOK contract. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsKeys ExportRoundsBuilder
 ExportRoundsSegment ExportRoundsSegmentInvariant ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext
 ExportRoundsChunkOffsets ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowStarts
 ExportRoundsWindowContext ExportRoundsWindowLimits ExportRoundsWindowGeometry ExportRoundsWindowFull.
Import ListNotations ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowSegment.
Theorem complete defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->
 ExportRoundsSegmentInvariant.SegOK A(ExportRoundsLaterContext.segment A Sel W)
 (atTable(ExportRoundsWindow.c0 W)(table A Sel))(atTable(ExportRoundsWindow.cEnd W)(table A Sel)).
Proof.
 intros Inv Full;constructor.
 - rewrite(ExportRoundsWindowSelect.tables_size defaults width P bs W A Sel Inv),
    (keys_size defaults width P bs W A Sel Inv);reflexivity.
 - apply ExportRoundsWindowLimits.mono with(defaults:=defaults)(width:=width)(P:=P)(bs:=bs);exact Inv.
 - rewrite(ExportRoundsWindowStarts.starts defaults width P bs W A Sel Inv 0 ltac:(lia));reflexivity.
 - rewrite(keys_size defaults width P bs W A Sel Inv);destruct Sel;reflexivity.
 - apply ExportRoundsWindowGeometry.geometry with(defaults:=defaults)(width:=width)(P:=P)(bs:=bs);exact Inv.
 - intros c Inside k Slot.
   rewrite(keys_size defaults width P bs W A Sel Inv),(count _ _ _ _ _ Inv)in Inside.
   assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
   destruct(table_at defaults width P bs W A Sel c(nth c bs[])Inv Found)as[Tab Key].
   rewrite(ExportRoundsWindowContext.get_some _ _ _ _ _ Key)in Slot.
   apply ExportRoundsWindowFull.complete_at with(defaults:=defaults)(width:=width)(P:=P)(bs:=bs)(b:=nth c bs[]);
    [exact Inv|exact Found|apply Full;exact Inside|exact Slot].
Qed.
End ExportRoundsWindowSegment.
Print Assumptions ExportRoundsWindowSegment.complete.
