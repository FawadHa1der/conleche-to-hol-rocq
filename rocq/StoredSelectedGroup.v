(** The positivity walk's reached mutual group uses the same canonical
    recorded presentation as outside recursor classes. Only syntactic
    group facts are reindexed here; semantic laws are read from the
    selected presentation itself. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockInstall BlockPositivity StoredLfpDatum
  StoredContainerCoverage StoredContainerGroup StoredFamilySelection NestGroupFacts.
Import ListNotations.
Unset Implicit Arguments.
Module StoredSelectedGroup.
Import BlockInstallation BlockPositivity.
Theorem names_transport:forall V ctx(old datum:StoredLfpDatum.Data V)hi us ds grp,
  length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  StoredLfpDatum.names old=StoredLfpDatum.names datum->
  StoredContainerGroup.Facts ctx old hi us ds grp->StoredContainerGroup.Facts ctx datum hi us ds grp.
Proof.
  intros V ctx old datum hi us ds grp count same facts;constructor.
  - exact(StoredContainerGroup.nonempty _ _ _ _ _ _ facts).
  - exact(StoredContainerGroup.distinct _ _ _ _ _ _ facts).
  - intro n;rewrite <-same;exact(StoredContainerGroup.complete _ _ _ _ _ _ facts n).
  - intros p inside.
    assert(named:In(fst p)(StoredLfpDatum.names datum)).
    { rewrite <-same;apply(StoredContainerGroup.complete _ _ _ _ _ _ facts);apply in_map;exact inside. }
    apply In_nth_error in named as[m found];exists m;split.
    + rewrite <-count;apply nth_error_Some;rewrite found;discriminate.
    + unfold StoredLfpDatum.member;symmetry;exact(nth_error_nth _ _ NAnon found).
  - exact(StoredContainerGroup.instantiated _ _ _ _ _ _ facts).
Qed.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Theorem expanded:forall n cv caps hi us ds ni cty grp,
  Env_find env n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  nestInstType ctx hi(mkNestKey n us ds)=ret(ni,cty)->
  nestGrowGroup ctx hi us ds(nestFrameMates ctx n)[(n,cty)]=ret grp->
  exists datum,StoredFamilySelection.select env blocks n=Some datum /\In datum blocks /\
    StoredContainerGroup.Facts ctx datum hi us ds grp /\
    forall p,In p grp->StoredFamilySelection.select env blocks(fst p)=Some datum.
Proof.
  intros n cv caps hi us ds ni cty grp found outside nonquot head run.
  destruct(StoredContainerGroup.expanded C M H env ctx cval presentations cover _ _ _ _ _ _ _ _ _
    found outside nonquot head run)as[old[recorded facts]].
  destruct(StoredFamilySelection.covered env ctx blocks cover
    (StoredContainerCoverage.names_length C M H cval presentations)n cv caps found outside nonquot)
    as[datum[chosen[stored[bound name]]]].
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover old recorded)as old_metadata.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum stored)as metadata.
  assert(inside:In n(map fst grp)).
  { destruct(NestGroupFacts.group ctx n hi us ds cty grp ni head run)as[hd[shape rest]];rewrite shape;left;reflexivity. }
  apply in_map_iff in inside as[p[pname pinside]].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ facts p pinside)as[m[mbound mname]].
  assert(old_name:StoredLfpDatum.member old m=n)by(congruence).
  assert(same:StoredLfpDatum.names old=StoredLfpDatum.names datum).
  { rewrite <-(StoredContainerCoverage.all_names env ctx old old_metadata m mbound cv caps
      ltac:(rewrite old_name;exact found)),
      <-(StoredContainerCoverage.all_names env ctx datum metadata _ bound cv caps ltac:(rewrite name;exact found));reflexivity. }
  pose proof(names_transport V ctx old datum hi us ds grp
    (StoredContainerCoverage.names_length C M H cval presentations datum stored)same facts)as selected_facts.
  exists datum;split;[exact chosen|split;[exact stored|split;[exact selected_facts|]]].
  intros row in_group;destruct(StoredContainerGroup.members _ _ _ _ _ _ selected_facts row in_group)as[m'[bound' name']].
  rewrite name',<-(StoredFamilySelection.same_members env ctx blocks cover datum stored _ m' bound bound'),name;exact chosen.
Qed.
End Group.
End StoredSelectedGroup.
Print Assumptions StoredSelectedGroup.expanded.
