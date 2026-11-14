(** The actual first-key guards and round-zero ordering make the whole window serially increasing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector
 ExportRoundsKeys ExportRoundsKeysFind ExportRoundsBuilder ExportRoundsBuilderShape ExportRoundsZeroShape ExportRoundsSegment
 ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext ExportRoundsRecordKeys ExportRoundsChunkOffsets
 ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowStarts ExportRoundsIncreasing.
Import ListNotations ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowOrder.
Theorem first_head A seg c t values:ExportRoundsZeroShape.Strong A t values->
 nth_error(ExportRoundsSegment.keys seg)c=Some(ExportRoundsBuilder.keys A t)->ExportRoundsAssembly.firstOK A seg c=true->
 forall i,nth_error values 0=Some i->nth c(ExportRoundsSegment.starts seg)0<=i.
Proof.
 intros[I[Head Unique]]Key Guard i Found;unfold ExportRoundsAssembly.firstOK in Guard;rewrite Key in Guard.
 apply Bool.orb_true_iff in Guard as[Empty|Low].
 - apply Nat.eqb_eq in Empty;pose proof(proj1(ExportRoundsBuilder.key_rep A t values I))as Size.
   assert(0<length values)by(apply nth_error_Some;rewrite Found;discriminate);lia.
 - apply Nat.leb_le in Low;cbn[ExportRoundsBuilder.keys ExportRoundsKeys.first]in Low.
   rewrite(Head i Found)in Low;exact Low.
Qed.
Theorem ids_order defaults width P bs W A(Sel:Sel A)c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsKeysFind.Strict(ExportRoundsRecordKeys.idsT(wt(table A Sel))(ExportRoundsChunkOffsets.recsOf width b))/\
 forall i,nth_error(ExportRoundsRecordKeys.idsT(wt(table A Sel))(ExportRoundsChunkOffsets.recsOf width b))0=Some i->
 atTable(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c))(table A Sel)<=i.
Proof.
 intros Inv Found;pose proof(strong defaults width P bs W A Sel c b Inv Found)as Strong.
 split;[exact(ExportRoundsBuilder.increasing A _ _ (proj1 Strong))|].
 intros i Head;destruct(table_at defaults width P bs W A Sel c b Inv Found)as[Tab Key].
 pose proof(first_head A _ c _ _ Strong Key(first_ok defaults width P bs W A Sel c b Inv Found)i Head)as Low.
 rewrite(ExportRoundsWindowStarts.starts defaults width P bs W A Sel Inv c ltac:(assert(c<length bs)by(apply nth_error_Some;rewrite Found;discriminate);lia))in Low;exact Low.
Qed.
Theorem chunk_inc defaults width P bs W c b:WinInv defaults width P bs W->nth_error bs c=Some b->
 Increasing(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c))(ExportRoundsChunkOffsets.recsOf width b).
Proof.
 intros Inv Found;apply ExportRoundsIncreasing.from_ids;intros[].
 - exact(ids_order defaults width P bs W Name Names c b Inv Found).
 - exact(ids_order defaults width P bs W Level Levels c b Inv Found).
 - exact(ids_order defaults width P bs W Expr Expressions c b Inv Found).
Qed.
Theorem increasing defaults width P bs W:WinInv defaults width P bs W->
 Increasing(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs).
Proof.
 intro Inv;unfold ExportRoundsChunkOffsets.chunkRecs;apply ExportRoundsIncreasing.chunks;intros c rs Found.
 rewrite nth_error_map in Found;destruct(nth_error bs c)as[b|]eqn:Byte;[|discriminate].
 cbn[option_map]in Found;inversion Found;subst rs.
 pose proof(chunk_inc defaults width P bs W c b Inv Byte)as Inc.
 unfold ctr,ctrAt,ExportRoundsChunkOffsets.winCtx in Inc;cbn[records start]in Inc.
 rewrite ExportRoundsChunkOffsets.offset_length in Inc;unfold ExportRoundsChunkOffsets.chunkRecs in Inc.
 rewrite<-firstn_map,ExportRoundsIncreasing.prefix_concat in Inc;exact Inc.
Qed.
End ExportRoundsWindowOrder.
Print Assumptions ExportRoundsWindowOrder.increasing.
