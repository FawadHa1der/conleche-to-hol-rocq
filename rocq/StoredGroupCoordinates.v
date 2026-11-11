(** The reached group may permute the recorded mutual block. Its semantic
    coordinates are obtained by actual name lookup, and every group row
    is proved to select the corresponding recorded member. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockPositivity StoredLfpDatum StoredContainerGroup.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupCoordinates.
Lemma find_exists:forall names n,In n names->exists i,InductiveBlocks.findNameIdx names n=Some i.
Proof.
  induction names as[|a names IH];intros n member;[contradiction|].
  cbn[InductiveBlocks.findNameIdx];destruct(Name_eqb a n)eqn:equal;[exists 0;reflexivity|].
  destruct member as[->|member];[rewrite Name_eqb_refl in equal;discriminate|].
  destruct(IH n member)as[i found];rewrite found;exists(S i);reflexivity.
Qed.
Lemma find_nth:forall names,NoDup names->forall i,i<length names->
  InductiveBlocks.findNameIdx names(nth i names NAnon)=Some i.
Proof.
  induction names as[|a names IH];intros unique[|i]bound;try(cbn in bound;lia).
  - cbn[InductiveBlocks.findNameIdx nth];rewrite Name_eqb_refl;reflexivity.
  - inversion unique;subst;cbn[InductiveBlocks.findNameIdx nth].
    destruct(Name_eqb a(nth i names NAnon))eqn:equal.
    + apply Name_eqb_eq in equal;exfalso;apply H1;rewrite equal;apply nth_In;cbn in bound;lia.
    + rewrite IH by(assumption||cbn in bound;lia);reflexivity.
Qed.
Definition index{V}(datum:StoredLfpDatum.Data V)n:=
  match InductiveBlocks.findNameIdx(StoredLfpDatum.names datum)n with Some i=>i|None=>0 end.
Definition coordinates{V}(datum:StoredLfpDatum.Data V)(grp:list(Name*Expr)):=map(fun p=>index datum(fst p))grp.
Theorem member:forall V(datum:StoredLfpDatum.Data V)n,
  length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->In n(StoredLfpDatum.names datum)->
  index datum n<StoredLfpDatum.members datum /\StoredLfpDatum.member datum(index datum n)=n.
Proof.
  intros V datum n count member;destruct(find_exists _ _ member)as[i found].
  unfold index;rewrite found;apply InductiveBlocks.findNameIdx_sound in found;split.
  - rewrite <-count;apply nth_error_Some;rewrite found;discriminate.
  - unfold StoredLfpDatum.member;exact(nth_error_nth _ _ NAnon found).
Qed.
Theorem selected:forall V ctx(datum:StoredLfpDatum.Data V)hi us ds grp,
  length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  StoredContainerGroup.Facts ctx datum hi us ds grp->forall j p,nth_error grp j=Some p->
  nth_error(coordinates datum grp)j=Some(index datum(fst p)) /\
  index datum(fst p)<StoredLfpDatum.members datum /\StoredLfpDatum.member datum(index datum(fst p))=fst p.
Proof.
  intros V ctx datum hi us ds grp count facts j p found;split.
  - unfold coordinates;rewrite nth_error_map,found;reflexivity.
  - apply member;[exact count|apply(StoredContainerGroup.complete _ _ _ _ _ _ facts)].
    apply in_map;apply nth_error_In in found;exact found.
Qed.
Theorem all:forall V ctx(datum:StoredLfpDatum.Data V)hi us ds grp,
  length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  NoDup(StoredLfpDatum.names datum)->StoredContainerGroup.Facts ctx datum hi us ds grp->
  forall m,m<StoredLfpDatum.members datum->In m(coordinates datum grp).
Proof.
  intros V ctx datum hi us ds grp count unique facts m bound.
  destruct(StoredContainerGroup.all_members V ctx datum hi us ds grp count facts m bound)as[_ member].
  apply in_map_iff in member as[p[equal inside]].
  apply in_map_iff;exists p;split;[|exact inside].
  rewrite equal;unfold index,StoredLfpDatum.member;rewrite find_nth by(assumption||lia);reflexivity.
Qed.
Theorem bounded:forall V ctx(datum:StoredLfpDatum.Data V)hi us ds grp,
  length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  StoredContainerGroup.Facts ctx datum hi us ds grp->
  Forall(fun m=>m<StoredLfpDatum.members datum)(coordinates datum grp).
Proof.
  intros V ctx datum hi us ds grp count facts;apply Forall_forall;intros m inside.
  apply in_map_iff in inside as[p[<- inside]].
  apply(member V datum(fst p)count);apply(StoredContainerGroup.complete _ _ _ _ _ _ facts);apply in_map;exact inside.
Qed.
End StoredGroupCoordinates.
Print Assumptions StoredGroupCoordinates.selected.
Print Assumptions StoredGroupCoordinates.all.
