(** The exact source SegOK interface used when publishing completed windows. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysRep ExportRoundsSegment ExportRoundsSegmentMonotone ExportRoundsWindowRanks.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsSegmentInvariant.
Record SegOK A(s:ExportRoundsSegment.Seg A)lo hi:Prop:=mkSegOK{
 tables:length(ExportRoundsSegment.tabs s)=length(ExportRoundsSegment.keys s);
 monotone:ExportRoundsSegmentMonotone.Mono A s;
 low:nth 0(ExportRoundsSegment.starts s)0=lo;
 high:nth(length(ExportRoundsSegment.keys s))(ExportRoundsSegment.starts s)0=hi;
 keys:ExportRoundsWindowRanks.Geometry(ExportRoundsSegment.keys s)(fun c=>nth c(ExportRoundsSegment.starts s)0);
 full:forall c,c<length(ExportRoundsSegment.keys s)->forall k,k<ExportRoundsKeys.count(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)->
  exists value,ExportRoundsSegment.getAt A s c k=Some value}.
Theorem limits A s lo hi:SegOK A s lo hi->lo<=hi.
Proof.
 intros[Tables Mono Low High Keys Full];rewrite<-Low,<-High.
 apply ExportRoundsSegmentMonotone.starts_le;auto;lia.
Qed.
Theorem idx_holds A s lo hi c j k:SegOK A s lo hi->c<length(ExportRoundsSegment.keys s)->
 ExportRoundsKeys.idx(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)j=Some k->
 c<length(ExportRoundsSegment.tabs s)/\ExportRoundsSegment.holds A s c j=true/\
 k<ExportRoundsKeys.count(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)/\
 ExportRoundsKeys.keyOf(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)k=j.
Proof.
 intros[Tables Mono Low High Keys Full]C Found.
 pose proof(ExportRoundsKeysRep.idx_sound _ _ _ Found)as[K Value].
 destruct(Keys c C)as[values[Rep[Strict Bounds]]];pose proof(Bounds k K)as Range.
 split;[lia|split;[unfold ExportRoundsSegment.holds;apply Bool.andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia|auto]].
Qed.
Theorem index_range A s lo hi c j k:SegOK A s lo hi->c<length(ExportRoundsSegment.keys s)->
 ExportRoundsKeys.idx(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)j=Some k->lo<=j<hi.
Proof.
 intros OK C Found;pose proof(idx_holds A s lo hi c j k OK C Found)as[Bound[Held Rest]].
 destruct OK as[Tables Mono Low High Keys Full];unfold ExportRoundsSegment.holds in Held.
 apply Bool.andb_true_iff in Held as[Left Right];apply Nat.leb_le in Left;apply Nat.ltb_lt in Right.
 pose proof(ExportRoundsSegmentMonotone.starts_le A s 0 c Mono ltac:(lia)ltac:(lia))as L.
 pose proof(ExportRoundsSegmentMonotone.starts_le A s(S c)(length(ExportRoundsSegment.keys s))Mono ltac:(lia)ltac:(lia))as H.
 rewrite Low in L;rewrite High in H;lia.
Qed.
End ExportRoundsSegmentInvariant.
Print Assumptions ExportRoundsSegmentInvariant.idx_holds.
Print Assumptions ExportRoundsSegmentInvariant.index_range.
