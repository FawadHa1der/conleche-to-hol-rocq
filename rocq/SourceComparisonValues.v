(** Checked source comparisons produce conditional equality of semantic
    argument values. The complete grading/context data is carried for each
    argument, including the structure eta projection list. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall MajorPreparation OpenTyping
  SourceFrame SourceContext SourceClaims SourceSpines SourceIotaCertificates SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceComparisonValues.
Import BlockInstallation MajorPreparation OpenTyping SourceFrame SourceContext.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Definition WeakEq(x y:V):=x<>pt->y<>pt->x=y.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cv:=(em_cval model).
Definition Ready e:=SourceIotaCertificates.Good env model phi d gamma rho e /\WellDenoted cv env phi rho(readAt d e).
Lemma ready:forall e,Frame d e->CtxOkS cv env phi d gamma e->LeavesGr cv env phi d e rho->
  WellDenoted cv env phi rho(readAt d e)->Ready e.
Proof. intros e hf hc hg hw;exact(conj(conj hf(conj hc hg))hw). Qed.
Lemma args:forall e,Ready e->Forall Ready(getAppArgs e).
Proof.
  intros e[hg hw];rewrite <-(mkAppN_getApp e)in hg,hw.
  destruct(proj1(SourceSpines.good env model phi d gamma rho _ _)hg)as[_ hargs].
  rewrite SourceSpines.reading in hw;destruct(SpineModel.wellDenoted_spine_inv cv env phi _ _ _ hw)as[_[hws _]].
  rewrite Forall_map in hws;rewrite Forall_forall in *;intros a ha;split;[apply hargs|apply hws];exact ha.
Qed.
Lemma first:forall xs n,Forall Ready xs->Forall Ready(firstn n xs).
Proof.
  intros xs n h;rewrite Forall_forall in *;intros e he;apply h.
  rewrite <-(firstn_skipn n xs);apply in_or_app;left;exact he.
Qed.
Lemma rest:forall xs n,Forall Ready xs->Forall Ready(skipn n xs).
Proof.
  intros xs n h;rewrite Forall_forall in *;intros e he;apply h.
  rewrite <-(firstn_skipn n xs);apply in_or_app;right;exact he.
Qed.
Lemma projections:forall sn e n,Ready e->towerSlotsAll env sn n=true->Forall Ready(etaProjs sn e n).
Proof.
  intros sn e n[he hw]ht;unfold etaProjs;apply Forall_map,Forall_forall;intros i hi.
  unfold towerSlotsAll in ht;apply forallb_forall with(x:=i)in ht;[|exact hi].
  destruct(Env_findProj env sn i)as[entry|]eqn:hentry;[|discriminate].
  split;[exact he|split;[exists entry;exact hentry|exact hw]].
Qed.
Lemma compared:forall xs ys,Sat cv env phi gamma rho->
  Forall2(SourceClaims.DefEq env model phi d)xs ys->Forall Ready xs->Forall Ready ys->
  Forall2 WeakEq(map(fun e=>interp cv env phi rho(readAt d e))xs)(map(fun e=>interp cv env phi rho(readAt d e))ys).
Proof.
  intros xs ys hs hd;induction hd;intros hx hy;cbn[map];[constructor|].
  inversion hx as[|? ?[[hfx[hcx hgx]]hwx]hxs];subst.
  inversion hy as[|? ?[[hfy[hcy hgy]]hwy]hys];subst.
  constructor;[intros hnx hny;exact(H gamma rho hfx hfy hcx hcy hs hgx hgy hwx hwy hnx hny)|apply IHhd;assumption].
Qed.
Lemma projection_values:forall sn e n,
  map(fun a=>interp cv env phi rho(readAt d a))(etaProjs sn e n)=
  map(fun i=>field(S i)(interp cv env phi rho(readAt d e)))(seq 0 n).
Proof. intros;unfold etaProjs;rewrite map_map;reflexivity. Qed.
End Values.
End SourceComparisonValues.
Print Assumptions SourceComparisonValues.compared.
