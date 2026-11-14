(** The actual fullAt guards make every round-zero slot readable in a finished window. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax ExportRoundsSelector ExportRoundsBuilder ExportRoundsChunkTable ExportRoundsSegment
 ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext ExportRoundsLate ExportRoundsChunkOffsets ExportRoundsAssembly
 ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowContext.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowFull.
Theorem selected A(Sel:Sel A)W c:ExportRoundsAssembly.fullAt W c=true->
 ExportRoundsChunkTable.full A(nth c(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel W))(ExportRoundsChunkTable.blank A))=true.
Proof.
 unfold ExportRoundsAssembly.fullAt;rewrite !Bool.andb_true_iff;intros[[N L]E];destruct Sel;assumption.
Qed.
Theorem slots A(t:ExportRoundsBuilder.TB A)ids lv ld:ExportRoundsBuilder.Inv A t ids->length lv=ExportRoundsBuilder.pending t->
 ExportRoundsChunkTable.SlotsOK A(ExportRoundsChunkTable.mkCTab A(ExportRoundsBuilder.data t)(ExportRoundsBuilder.late t)(ExportRoundsBuilder.slots t)lv ld).
Proof. intros I Length k Bound Late;cbn[ExportRoundsChunkTable.values];rewrite Length;exact(ExportRoundsBuilder.late_slot A t ids I k Bound Late). Qed.
Theorem complete_at defaults width P bs W A(Sel:Sel A)c b k:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsAssembly.fullAt W c=true->
 k<length(ExportRoundsBuilder.data(builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b))))->
 exists v,ExportRoundsSegment.getAt A(ExportRoundsLaterContext.segment A Sel W)c k=Some v.
Proof.
 intros Inv Found Full Inside;destruct(table_at defaults width P bs W A Sel c b Inv Found)as[[T[At[Data[Late[Slots Live]]]]]Key].
 pose proof(selected A Sel W c Full)as Complete;rewrite(ExportRoundsWindowContext.get_some _ _ _ _ _ At)in Complete.
 assert(SlotOK:ExportRoundsChunkTable.SlotsOK A T).
 {intros i Bound IsLate;rewrite Data in Bound;rewrite Late in IsLate;rewrite Slots.
  destruct Live as[Lv[Ld Good]];rewrite Lv.
  exact(ExportRoundsBuilder.late_slot A _ _ (proj1(strong defaults width P bs W A Sel c b Inv Found))i Bound IsLate). }
 destruct(ExportRoundsChunkTable.complete A T k SlotOK Complete ltac:(rewrite Data;exact Inside))as[v Value].
 exists v;unfold ExportRoundsSegment.getAt;rewrite At;exact Value.
Qed.
End ExportRoundsWindowFull.
Print Assumptions ExportRoundsWindowFull.complete_at.
