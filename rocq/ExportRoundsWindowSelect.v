(** Typed source selections of the actual assembled window invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsTagged ExportRoundsBuilder
 ExportRoundsZero ExportRoundsZeroShape ExportRoundsZeroGood ExportRoundsZeroGoodRun ExportRoundsPendingRun
 ExportRoundsZeroReferences ExportRoundsRecordKeys ExportRoundsWindow ExportRoundsLaterContext ExportRoundsLate
 ExportRoundsChunkOffsets ExportRoundsWindowInvariant ExportRoundsSegment ExportRoundsStarts ExportRoundsAssembly.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowSelect.
Definition builder A(Sel:Sel A):ExportRoundsZero.R0->ExportRoundsBuilder.TB A:=
 match Sel in Sel B return ExportRoundsZero.R0->ExportRoundsBuilder.TB B with
 |Names=>ExportRoundsZero.names|Levels=>ExportRoundsZero.levels|Expressions=>ExportRoundsZero.expressions end.
Theorem table_at defaults width P bs W A(Sel:Sel A)c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 TabAt A(ExportRoundsLaterContext.segment A Sel W)c
 (builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))
 (ExportRoundsLate.LateOK A(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(inject A Sel)
 (builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))).
Proof.
 intros Inv Found;destruct(chunk defaults width P bs W Inv c b Found)as[Bad[N[L[E Rest]]]];destruct Sel;assumption.
Qed.
Theorem strong defaults width P bs W A(Sel:Sel A)c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsZeroShape.Strong A(builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))
 (ExportRoundsRecordKeys.idsT(ExportRoundsCounterOrder.wt(table A Sel))(ExportRoundsChunkOffsets.recsOf width b)).
Proof.
 intros Inv Found;destruct(chunk defaults width P bs W Inv c b Found)as[Bad Rest].
 destruct(ExportRoundsPendingRun.round0_spec defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)Bad)as[[N[L E]]Rest'];destruct Sel;assumption.
Qed.
Theorem entries defaults width P bs W A(Sel:Sel A)c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsZeroReferences.Entries A Sel P(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.recsOf width b)
 (builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))
 (ExportRoundsRecordKeys.idsT(ExportRoundsCounterOrder.wt(table A Sel))(ExportRoundsChunkOffsets.recsOf width b)).
Proof.
 intros Inv Found;destruct(chunk defaults width P bs W Inv c b Found)as[Bad Rest].
 destruct(ExportRoundsZeroGoodRun.computed_entries defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)Bad)as[N[L E]];destruct Sel;assumption.
Qed.
Theorem tables_size defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel W))=ExportRoundsWindow.chunks W.
Proof. intros I;destruct Sel;[exact(name_tables _ _ _ _ _ I)|exact(level_tables _ _ _ _ _ I)|exact(expr_tables _ _ _ _ _ I)]. Qed.
Theorem keys_size defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 length(ExportRoundsSegment.keys(ExportRoundsLaterContext.segment A Sel W))=ExportRoundsWindow.chunks W.
Proof. intros I;destruct Sel;[exact(name_keys _ _ _ _ _ I)|exact(level_keys _ _ _ _ _ I)|exact(expr_keys _ _ _ _ _ I)]. Qed.
Theorem starts defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 ExportRoundsSegment.starts(ExportRoundsLaterContext.segment A Sel W)=
 ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsLaterContext.segment A Sel W))0
 (ExportRoundsCounterOrder.atTable(ExportRoundsWindow.c0 W)(table A Sel))[ExportRoundsCounterOrder.atTable(ExportRoundsWindow.c0 W)(table A Sel)].
Proof. intros I;destruct Sel;[exact(name_starts _ _ _ _ _ I)|exact(level_starts _ _ _ _ _ I)|exact(expr_starts _ _ _ _ _ I)]. Qed.
Theorem first_ok defaults width P bs W A(Sel:Sel A)c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsAssembly.firstOK A(ExportRoundsLaterContext.segment A Sel W)c=true.
Proof. intros I Found;destruct(chunk _ _ _ _ _ I c b Found)as[Bad[NT[LT[ET[N[L E]]]]]];destruct Sel;assumption. Qed.
End ExportRoundsWindowSelect.
