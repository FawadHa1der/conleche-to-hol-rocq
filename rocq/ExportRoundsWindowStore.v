(** Every value stored by an accepted window is Good at its actual key. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsGood ExportRoundsSelector ExportRoundsKeys ExportRoundsBuilder ExportRoundsChunkTable
 ExportRoundsSegment ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext ExportRoundsLate ExportRoundsChunkOffsets
 ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowStore.
Theorem store_at defaults width P bs W A(Sel:Sel A)c b k v:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsSegment.getAt A(ExportRoundsLaterContext.segment A Sel W)c k=Some v->
 exists K,nth_error(ExportRoundsSegment.keys(ExportRoundsLaterContext.segment A Sel W))c=Some K/\
 ExportRoundsGood.Good(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsKeys.keyOf K k)(inject A Sel v).
Proof.
 intros Inv Found Value;destruct(table_at defaults width P bs W A Sel c b Inv Found)as[[T[At[Data[Late[Slots Live]]]]]Key].
 unfold ExportRoundsSegment.getAt in Value;rewrite At in Value;unfold ExportRoundsChunkTable.get in Value;rewrite Data,Late,Slots in Value.
 exists(ExportRoundsBuilder.keys A(builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b))));split;[exact Key|].
 eapply ExportRoundsLate.get_good.
 - exact(proj1(strong defaults width P bs W A Sel c b Inv Found)).
 - exact(entries defaults width P bs W A Sel c b Inv Found).
 - apply ExportRoundsChunkOffsets.embedded;exact Found.
 - exact Live.
 - exact Value.
Qed.
Theorem store defaults width P bs W A(Sel:Sel A)c k v:WinInv defaults width P bs W->
 ExportRoundsSegment.getAt A(ExportRoundsLaterContext.segment A Sel W)c k=Some v->
 exists K,nth_error(ExportRoundsSegment.keys(ExportRoundsLaterContext.segment A Sel W))c=Some K/\
 ExportRoundsGood.Good(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsKeys.keyOf K k)(inject A Sel v).
Proof.
 intros Inv Value.
 assert(Inside:c<length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel W))).
 {unfold ExportRoundsSegment.getAt in Value;destruct(nth_error(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel W))c)eqn:Found;[apply nth_error_Some;rewrite Found;discriminate|discriminate]. }
 rewrite(tables_size defaults width P bs W A Sel Inv),(count defaults width P bs W Inv)in Inside.
 assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Inside).
 eapply store_at;[exact Inv|exact Found|exact Value].
Qed.
End ExportRoundsWindowStore.
Print Assumptions ExportRoundsWindowStore.store.
