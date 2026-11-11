(** Complete named coverage and ordered container metadata persist when
    new checked blocks are appended. Existing advertised constructors
    must already resolve, so a later fresh name cannot change the filter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity StoredLfpDatum
  StoredContainerCoverage StoredContainerGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCoverageTransport.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Module Pn:=StoredContainerCoverage.
Definition context(env:Env):=mkNestCtx[][]0[][]LZero(Env_find env).
Definition AllFamilies{V}(env:Env)(blocks:list(D.Data V)):Prop:=
  forall n cv caps,Env_find env n=Some(CIInd cv caps)->n<>quotName->
    exists datum,In datum blocks /\exists m,m<D.members datum /\D.member datum m=n.
Definition Metadata{V}(env:Env)(blocks:list(D.Data V)):Prop:=
  forall ctx,(forall n,ctxFind ctx n=Env_find env n)->forall datum,In datum blocks->Pn.BlockOk env ctx datum.
Lemma empty_families:forall V,@AllFamilies V Env_empty[].
Proof. intros V n cv caps hf;discriminate. Qed.
Lemma empty_metadata:forall V,@Metadata V Env_empty[].
Proof. intros V ctx find datum impossible;contradiction. Qed.
Theorem cover:forall V env(blocks:list(D.Data V)),AllFamilies env blocks->Metadata env blocks->
  forall ctx,(forall n,ctxFind ctx n=Env_find env n)->Pn.Cover env ctx blocks.
Proof.
  intros V env blocks families metadata ctx find;constructor;[exact find| |exact(metadata ctx find)].
  intros n cv caps hf outside nq;exact(families n cv caps hf nq).
Qed.
Theorem extend_families:forall V env next(old added:list(D.Data V)),
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->AllFamilies env old->
  (forall n cv caps,Env_find next n=Some(CIInd cv caps)->Env_find env n=None->n<>quotName->
    exists datum,In datum added /\exists m,m<D.members datum /\D.member datum m=n)->
  AllFamilies next(old++added).
Proof.
  intros V env next old added lookup prior new n cv caps hf nq.
  destruct(Env_find env n)as[ci|]eqn:hold.
  - pose proof(lookup n ci hold)as he;rewrite hf in he;inversion he;subst ci.
    destruct(prior n cv caps hold nq)as[datum[hd hm]];exists datum;split;[apply in_app_iff;left;exact hd|exact hm].
  - destruct(new n cv caps hf hold nq)as[datum[hd hm]];exists datum;split;[apply in_app_iff;right;exact hd|exact hm].
Qed.
Theorem extend_metadata:forall V env next(old added:list(D.Data V)),
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->StoredContainerGrowth.ConstructorNames env->
  Metadata env old->Metadata next added->Metadata next(old++added).
Proof.
  intros V env next old added lookup names prior new ctx find datum hi;apply in_app_iff in hi as[hi|hi].
  - exact(StoredContainerGrowth.block env next(context env)ctx lookup(fun _=>eq_refl)find names V datum
      (prior(context env)(fun _=>eq_refl)datum hi)).
  - exact(new ctx find datum hi).
Qed.
End StoredCoverageTransport.
Print Assumptions StoredCoverageTransport.extend_metadata.
