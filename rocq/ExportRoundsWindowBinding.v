(** Every binding in the original records is readable from a completed window. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsBuilder ExportRoundsKeys
 ExportRoundsKeysRep ExportRoundsZero ExportRoundsZeroShape ExportRoundsRecordKeys ExportRoundsLineKeys ExportRoundsWindow
 ExportRoundsLaterContext ExportRoundsChunkOffsets ExportRoundsAssembly ExportRoundsWindowInvariant
 ExportRoundsWindowSelect ExportRoundsWindowContext ExportRoundsWindowPositions ExportRoundsWindowSegment
 ExportRoundsSegment ExportRoundsSegmentInvariant ExportRoundsSegmentMonotone.
Import ListNotations ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowBinding.
Theorem binding defaults width P bs W A(Sel:Sel A)p r j:WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->
 nth_error(ExportRoundsChunkOffsets.chunkRecs width bs)p=Some r->idAt(table A Sel)r=Some j->
 atTable(ExportRoundsWindow.c0 W)(table A Sel)<=j<atTable(ExportRoundsWindow.cEnd W)(table A Sel)/\
 exists v,ExportRoundsSegment.get A(ExportRoundsLaterContext.segment A Sel W)j=Some v.
Proof.
 intros Inv Full Found Id;destruct(ExportRoundsWindowPositions.record width bs p r Found)as[c[b[q[Chunk[Record Position]]]]].
 pose proof(strong defaults width P bs W A Sel c b Inv Chunk)as[Build[Head Unique]].
 pose proof(ExportRoundsLineKeys.key_line A _ _ (table A Sel)q r j Build Record Id)as[Slot Value].
 destruct(table_at defaults width P bs W A Sel c b Inv Chunk)as[Tab Key].
 set(s:=ExportRoundsLaterContext.segment A Sel W).
 set(t:=builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))in *.
 set(k:=length(ExportRoundsRecordKeys.idsT(wt(table A Sel))(firstn q(ExportRoundsChunkOffsets.recsOf width b))))in *.
 pose proof(ExportRoundsBuilder.key_rep A t _ Build)as Rep.
 assert(Index:ExportRoundsKeys.idx(ExportRoundsBuilder.keys A t)j=Some k).
 {rewrite<-Value,(ExportRoundsKeysRep.key_of _ _ k(proj2 Rep))by(rewrite<- (proj1 Rep);exact Slot).
  apply ExportRoundsKeysRep.idx_at;[exact Rep|exact(ExportRoundsBuilder.increasing A t _ Build)|rewrite<-(proj1 Rep);exact Slot]. }
 assert(Bound:c<length(ExportRoundsSegment.keys s)).
 {unfold s;rewrite(keys_size defaults width P bs W A Sel Inv),(count _ _ _ _ _ Inv);apply nth_error_Some;rewrite Chunk;discriminate. }
 assert(Indexed:ExportRoundsKeys.idx(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)j=Some k).
 {rewrite(ExportRoundsWindowContext.get_some _ _ _ _ _ Key);exact Index. }
 pose proof(ExportRoundsWindowSegment.complete defaults width P bs W A Sel Inv Full)as OK;fold s in OK.
 split;[exact(ExportRoundsSegmentInvariant.index_range A s _ _ c j k OK Bound Indexed)|].
 destruct(ExportRoundsSegmentInvariant.idx_holds A s _ _ c j k OK Bound Indexed)as[Tables[Held[Inside Equal]]].
 destruct(ExportRoundsSegmentInvariant.full A s _ _ OK c Bound k Inside)as[v Read].
 exists v;rewrite(ExportRoundsSegmentMonotone.get_holds A s c j(ExportRoundsSegmentInvariant.monotone A s _ _ OK)Tables Held).
 unfold ExportRoundsSegment.atC;fold s in Key;rewrite Key,Index;exact Read.
Qed.
End ExportRoundsWindowBinding.
Print Assumptions ExportRoundsWindowBinding.binding.
