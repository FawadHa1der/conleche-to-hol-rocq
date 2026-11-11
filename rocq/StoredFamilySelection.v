(** Canonical selection by the stored mutual-member list. Independent
    class and positivity lookups must choose the same recorded datum,
    even if more than one presentation records the same family names. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity StoredLfpDatum
  StoredContainerCoverage StoredContainerGrowth StoredGroupCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFamilySelection.
Definition select{V}(env:Env)(blocks:list(StoredLfpDatum.Data V))n:=
  match Env_find env n with
  | Some(CIInd _ caps)=>find(fun datum=>list_Name_eqb(StoredLfpDatum.names datum)(caps_all caps))blocks
  | _=>None
  end.
Lemma find_names:forall V(blocks:list(StoredLfpDatum.Data V))names,
  (exists datum,In datum blocks /\StoredLfpDatum.names datum=names)->
  exists datum,find(fun datum=>list_Name_eqb(StoredLfpDatum.names datum)names)blocks=Some datum /\
    In datum blocks /\StoredLfpDatum.names datum=names.
Proof.
  intros V blocks names witness.
  destruct(find(fun datum=>list_Name_eqb(StoredLfpDatum.names datum)names)blocks)as[datum|]eqn:found.
  - apply find_some in found as[recorded equal];exists datum;split;[reflexivity|split;[exact recorded|apply list_Name_eqb_eq;exact equal]].
  - destruct witness as[datum[recorded equal]];pose proof(find_none _ _ found datum recorded)as absent.
    cbn in absent;rewrite equal,list_Name_eqb_refl in absent;discriminate.
Qed.
Section Selection.
Context{V:Type}.
Variables(env:Env)(ctx:BlockPositivity.NestCtx)(blocks:list(StoredLfpDatum.Data V)).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis names:forall datum,In datum blocks->length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem at_member:forall datum,In datum blocks->forall m,m<StoredLfpDatum.members datum->
  exists selected,select env blocks(StoredLfpDatum.member datum m)=Some selected /\
    In selected blocks /\StoredLfpDatum.names selected=StoredLfpDatum.names datum.
Proof.
  intros datum recorded m bound.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)as metadata.
  destruct(StoredContainerGrowth.member_visible env ctx(StoredContainerCoverage.find_matches env ctx blocks cover)
    V datum metadata m bound)as[cv[caps found]].
  pose proof(StoredContainerCoverage.all_names env ctx datum metadata m bound cv caps found)as all_names.
  unfold select;rewrite found,all_names;apply find_names;exists datum;auto.
Qed.
Theorem covered:forall n cv caps,Env_find env n=Some(CIInd cv caps)->
  Name_mem n(BlockPositivity.ctxNames ctx)=false->n<>quotName->
  exists datum,select env blocks n=Some datum /\In datum blocks /\
    StoredGroupCoordinates.index datum n<StoredLfpDatum.members datum /\
    StoredLfpDatum.member datum(StoredGroupCoordinates.index datum n)=n.
Proof.
  intros n cv caps found outside nonquot.
  destruct(StoredContainerCoverage.external env ctx blocks cover n cv caps found outside nonquot)
    as[old[recorded[m[bound name]]]].
  destruct(at_member old recorded m bound)as[datum[chosen[stored same]]].
  rewrite name in chosen;exists datum;split;[exact chosen|split;[exact stored|]].
  apply StoredGroupCoordinates.member;[exact(names datum stored)|rewrite same,<-name].
  unfold StoredLfpDatum.member;apply nth_In;rewrite names by exact recorded;exact bound.
Qed.
Theorem same_members:forall datum,In datum blocks->forall m m',
  m<StoredLfpDatum.members datum->m'<StoredLfpDatum.members datum->
  select env blocks(StoredLfpDatum.member datum m)=select env blocks(StoredLfpDatum.member datum m').
Proof.
  intros datum recorded m m' bound bound'.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)as metadata.
  destruct(StoredContainerGrowth.member_visible env ctx(StoredContainerCoverage.find_matches env ctx blocks cover)
    V datum metadata m bound)as[cv[caps found]].
  destruct(StoredContainerGrowth.member_visible env ctx(StoredContainerCoverage.find_matches env ctx blocks cover)
    V datum metadata m' bound')as[cv'[caps' found']].
  unfold select;rewrite found,found',
    (StoredContainerCoverage.all_names env ctx datum metadata m bound cv caps found),
    (StoredContainerCoverage.all_names env ctx datum metadata m' bound' cv' caps' found');reflexivity.
Qed.
End Selection.
End StoredFamilySelection.
Print Assumptions StoredFamilySelection.covered.
Print Assumptions StoredFamilySelection.same_members.
