(** Accepted windows supply the exact geometry and reference contracts used by roundR. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector ExportRoundsKeys
 ExportRoundsBuilder ExportRoundsChunkTable ExportRoundsSegment ExportRoundsZero ExportRoundsWindow ExportRoundsLater
 ExportRoundsLaterContext ExportRoundsChunkOffsets ExportRoundsWindowInvariant ExportRoundsWindowSelect
 ExportRoundsWindowStarts ExportRoundsWindowStore.
Import ListNotations ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowContext.
Lemma get_some A(xs:list A)c x default:nth_error xs c=Some x->nth c xs default=x.
Proof. apply nth_error_nth. Qed.
Theorem geometry defaults width P bs W c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsWindow.geo W c=ExportRoundsLaterContext.expected c
 (ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c))
 (ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)).
Proof.
 intros Inv Found.
 destruct(table_at defaults width P bs W Name Names c b Inv Found)as[[NT[NAt[NData[NLate[NSlots NLive]]]]]NKey].
 pose proof(get_some _ _ _ _ (ExportRoundsChunkTable.blank Name)NAt)as NGet.
 pose proof(get_some _ _ _ _ ExportRoundsKeys.default NKey)as NKGet.
 destruct(table_at defaults width P bs W Level Levels c b Inv Found)as[[LT[LAt[LData[LLate[LSlots LLive]]]]]LKey].
 pose proof(get_some _ _ _ _ (ExportRoundsChunkTable.blank Level)LAt)as LGet.
 pose proof(get_some _ _ _ _ ExportRoundsKeys.default LKey)as LKGet.
 destruct(table_at defaults width P bs W Expr Expressions c b Inv Found)as[[ET[EAt[EData[ELate[ESlots ELive]]]]]EKey].
 pose proof(get_some _ _ _ _ (ExportRoundsChunkTable.blank Expr)EAt)as EGet.
 pose proof(get_some _ _ _ _ ExportRoundsKeys.default EKey)as EKGet.
 cbn[ExportRoundsLaterContext.segment]in NGet,LGet,EGet,NKGet,LKGet,EKGet.
 cbn[builder]in NKGet,LKGet,EKGet,NData,LData,EData,NLate,LLate,ELate,NSlots,LSlots,ESlots.
 unfold ExportRoundsWindow.geo,ExportRoundsLaterContext.expected.
 rewrite NGet,LGet,EGet,NKGet,LKGet,EKGet,NData,LData,EData,NLate,LLate,ELate,NSlots,LSlots,ESlots.
 f_equal.
 - exact(ExportRoundsWindowStarts.starts defaults width P bs W Name Names Inv c ltac:(assert(c<length bs)by(apply nth_error_Some;rewrite Found;discriminate);lia)).
 - exact(ExportRoundsWindowStarts.starts defaults width P bs W Level Levels Inv c ltac:(assert(c<length bs)by(apply nth_error_Some;rewrite Found;discriminate);lia)).
 - exact(ExportRoundsWindowStarts.starts defaults width P bs W Expr Expressions Inv c ltac:(assert(c<length bs)by(apply nth_error_Some;rewrite Found;discriminate);lia)).
Qed.
Theorem chunk_context defaults width P bs W c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsLaterContext.ChunkCtx defaults(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)P W c
 (ExportRoundsChunkOffsets.recsOf width b)(ExportRoundsChunkOffsets.chunkOff width bs c).
Proof.
 intros Inv Found;constructor.
 - apply ExportRoundsChunkOffsets.embedded;exact Found.
 - exact(proj1(chunk _ _ _ _ _ Inv c b Found)).
 - apply geometry;assumption.
 - intros A Sel e k w Before Value;apply ExportRoundsWindowStore.store with(defaults:=defaults);assumption.
Qed.
Theorem initial_late defaults width P bs W c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsLaterContext.LateAll(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)
 (ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b))(ExportRoundsLater.initial W c).
Proof.
 intros Inv Found.
 destruct(table_at defaults width P bs W Name Names c b Inv Found)as[[NT[NAt[NData[NLate[NSlots NLive]]]]]NKey].
 pose proof(get_some _ _ _ _ (ExportRoundsChunkTable.blank Name)NAt)as NGet.
 destruct(table_at defaults width P bs W Level Levels c b Inv Found)as[[LT[LAt[LData[LLate[LSlots LLive]]]]]LKey].
 pose proof(get_some _ _ _ _ (ExportRoundsChunkTable.blank Level)LAt)as LGet.
 destruct(table_at defaults width P bs W Expr Expressions c b Inv Found)as[[ET[EAt[EData[ELate[ESlots ELive]]]]]EKey].
 pose proof(get_some _ _ _ _ (ExportRoundsChunkTable.blank Expr)EAt)as EGet.
 cbn[ExportRoundsLaterContext.segment]in NGet,LGet,EGet.
 unfold ExportRoundsLater.initial;rewrite NGet,LGet,EGet;exact(conj NLive(conj LLive ELive)).
Qed.
End ExportRoundsWindowContext.
Print Assumptions ExportRoundsWindowContext.chunk_context.
Print Assumptions ExportRoundsWindowContext.initial_late.
