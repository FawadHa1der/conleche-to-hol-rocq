(** The exact source argument slices used by an executed recursor call.
    Their values form the prefix/index/major spine consumed by the graph
    model; no constructor presentation or major nonpoint claim is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics OpenTyping
  SourceSpines SpineModel SourceProjectionTypes OrdinaryIotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRuntimeArguments.
Import OpenTyping.
Lemma split:forall(A:Type)(xs:list A)mi rp z,length xs=mi+1->rp<=mi->
  xs=firstn rp xs++skipn rp(firstn mi xs)++[nth mi xs z].
Proof.
  intros A xs mi rp z hn hp.
  rewrite(OrdinaryIotaExecution.last_split A xs mi z hn)at 1.
  rewrite <-(firstn_skipn rp(firstn mi xs))at 1.
  rewrite firstn_firstn,Nat.min_l by exact hp.
  symmetry;apply app_assoc.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(phi:Name->nat)(d:nat)(rho:nat->V).
Local Definition value e:=interp cval env phi rho(readAt d e).
Theorem spine:forall e name us mi rp,
  getAppFn e=EConst name us->length(getAppArgs e)=mi+1->rp<=mi->
  WellDenoted cval env phi rho(readAt d e)->
  let values:=map value(firstn rp(getAppArgs e))in
  let indices:=map value(skipn rp(firstn mi(getAppArgs e)))in
  let major:=value(nth mi(getAppArgs e)(EBVar 0))in
  SpineModel.Slots(SourceProjectionTypes.head cval env phi name us)(values++indices++[major]) /\
  value e=SpineModel.apps(SourceProjectionTypes.head cval env phi name us)(values++indices++[major]).
Proof.
  intros e name us mi rp hh hn hp hw values indices major.
  assert(hvalues:map value(getAppArgs e)=values++indices++[major]).
  { rewrite(split Expr(getAppArgs e)mi rp(EBVar 0)hn hp)at 1.
    rewrite !map_app;reflexivity. }
  assert(hr:readAt d e=mkAppN(EConst name us)(map(readAt d)(getAppArgs e))).
  { rewrite <-(mkAppN_getApp e)at 1;rewrite SourceSpines.reading,hh;reflexivity. }
  rewrite hr in hw;destruct(SpineModel.wellDenoted_spine_inv cval env phi _ _ _ hw)as[_[_ hs]].
  rewrite map_map in hs;change(SpineModel.Slots(SourceProjectionTypes.head cval env phi name us)(map value(getAppArgs e)))in hs.
  split;[rewrite <-hvalues;exact hs|].
  unfold value at 1;rewrite hr,SpineModel.interp_apps,map_map.
  change(SpineModel.apps(SourceProjectionTypes.head cval env phi name us)(map value(getAppArgs e))=
    SpineModel.apps(SourceProjectionTypes.head cval env phi name us)(values++indices++[major])).
  rewrite hvalues;reflexivity.
Qed.
End Reading.
End SourceRuntimeArguments.
Print Assumptions SourceRuntimeArguments.spine.
