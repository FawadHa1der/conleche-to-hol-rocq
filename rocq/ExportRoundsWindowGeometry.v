(** Every accepted window key lies in exactly its source chunk interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysRep ExportRoundsKeysFind ExportRoundsBuilder
 ExportRoundsSelector ExportRoundsRecordKeys ExportRoundsCounterOrder ExportRoundsSegment ExportRoundsWindowRanks
 ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext ExportRoundsChunkOffsets ExportRoundsStarts
 ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowContext ExportRoundsWindowOrder.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowGeometry.
Lemma key_bounds K values lo:ExportRoundsKeysRep.Rep K values->ExportRoundsKeysFind.Strict values->
 (forall i,nth_error values 0=Some i->lo<=i)->forall k,k<ExportRoundsKeys.count K->
 lo<=ExportRoundsKeys.keyOf K k<ExportRoundsStarts.next K lo.
Proof.
 intros[Count Shape]Strict Head k Inside.
 assert(KRange:k<length values)by lia.
 rewrite(ExportRoundsKeysRep.key_of K values k Shape KRange);split.
 - pose proof(Head(nth 0 values 0)ltac:(apply nth_error_nth';lia))as Lower.
   destruct k;[exact Lower|pose proof(Strict 0(S k)ltac:(lia)KRange);lia].
 - unfold ExportRoundsStarts.next;destruct(ExportRoundsKeys.count K=?0)eqn:Empty;[apply Nat.eqb_eq in Empty;lia|].
   rewrite(ExportRoundsKeysRep.key_of K values(ExportRoundsKeys.count K-1)Shape ltac:(lia)),Count.
   destruct(Nat.eq_dec k(length values-1));[subst;lia|pose proof(Strict k(length values-1)ltac:(lia)ltac:(lia));lia].
Qed.
Lemma next_start A(s:ExportRoundsSegment.Seg A)a c K:
 ExportRoundsSegment.starts s=ExportRoundsStarts.go(ExportRoundsSegment.keys s)0 a[a]->
 nth_error(ExportRoundsSegment.keys s)c=Some K->
 nth(S c)(ExportRoundsSegment.starts s)0=ExportRoundsStarts.next K(nth c(ExportRoundsSegment.starts s)0).
Proof.
 intros Starts Found;assert(Inside:c<length(ExportRoundsSegment.keys s))by(apply nth_error_Some;rewrite Found;discriminate).
 rewrite Starts,!ExportRoundsStarts.starts_at by lia;apply ExportRoundsStarts.spec_step;exact Found.
Qed.
Theorem geometry defaults width P bs W A(Sel:Sel A):WinInv defaults width P bs W->
 ExportRoundsWindowRanks.Geometry(ExportRoundsSegment.keys(ExportRoundsLaterContext.segment A Sel W))
 (fun c=>nth c(ExportRoundsSegment.starts(ExportRoundsLaterContext.segment A Sel W))0).
Proof.
 intros Inv c Inside.
 assert(Bound:c<length bs)by(rewrite(ExportRoundsWindowSelect.keys_size defaults width P bs W A Sel Inv),(count _ _ _ _ _ Inv)in Inside;exact Inside).
 assert(Found:nth_error bs c=Some(nth c bs[]))by(apply nth_error_nth';exact Bound).
 pose proof(strong defaults width P bs W A Sel c(nth c bs[])Inv Found)as Strong.
 destruct(table_at defaults width P bs W A Sel c(nth c bs[])Inv Found)as[Tab Key].
 pose proof(ExportRoundsWindowContext.get_some _ _ _ _ ExportRoundsKeys.default Key)as KGet;rewrite KGet.
 exists(ExportRoundsRecordKeys.idsT(ExportRoundsCounterOrder.wt(table A Sel))(ExportRoundsChunkOffsets.recsOf width(nth c bs[]))).
 pose proof(ExportRoundsBuilder.key_rep A _ _ (proj1 Strong))as Rep.
 pose proof(ExportRoundsBuilder.increasing A _ _ (proj1 Strong))as Strict.
 split;[exact Rep|split;[exact Strict|intros k Slot]].
 rewrite(next_start A _ _ c _ (ExportRoundsWindowSelect.starts defaults width P bs W A Sel Inv)Key).
 apply key_bounds with(values:=ExportRoundsRecordKeys.idsT(ExportRoundsCounterOrder.wt(table A Sel))(ExportRoundsChunkOffsets.recsOf width(nth c bs[])));
 [exact Rep|exact Strict| |exact Slot].
 eapply ExportRoundsWindowOrder.first_head;[exact Strong|exact Key|apply first_ok with(defaults:=defaults)(width:=width)(P:=P)(bs:=bs)(b:=nth c bs[]);assumption].
Qed.
End ExportRoundsWindowGeometry.
Print Assumptions ExportRoundsWindowGeometry.geometry.
