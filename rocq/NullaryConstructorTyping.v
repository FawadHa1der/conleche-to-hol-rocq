(** A saturated nullary constructor inhabits its exact named former
    application. This uses the stored raw telescope, the graded input
    spine and EnvModel typing; no inference callback or constructor-value
    equation is assumed. Universe instances are arbitrary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  HoleMono SpineModel BlockParameterValues FormerReplacementReading UniverseRuleReading.
Import ListNotations.
Unset Implicit Arguments.
Module NullaryConstructorTyping.
Import BlockInstallation.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Lemma arity:forall n T ds body,B.stripPis n T=Some(ds,body)->SpineModel.teleArity n T=true.
Proof.
  induction n;intros T ds body hs;[reflexivity|].
  destruct T;try discriminate;cbn[B.stripPis]in hs.
  destruct(B.stripPis n T2)as[[fs tail]|]eqn:ht;try discriminate.
  cbn[SpineModel.teleArity];eapply IHn;exact ht.
Qed.
Section Typing.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env).
Local Abbreviation cv:=(em_cval model).
Lemma fit_tail:forall xs phi rho T ds body rest,
  B.stripPis(length xs)T=Some(ds,body)->
  SpineModel.TeleFit cv env phi rho T xs rest->
  WellDenoted cv env phi rho T->IsTy(interp cv env phi rho T)->
  rest=interp cv env phi(HM.consList xs rho)body /\
  WellDenoted cv env phi(HM.consList xs rho)body /\
  IsTy(interp cv env phi(HM.consList xs rho)body).
Proof.
  induction xs as[|x xs ih];intros phi rho T ds body rest hs hf hw ht.
  - cbn[B.stripPis length]in hs;inversion hs;subst ds body.
    split;[apply SpineModel.fit_nil_inv;exact hf|split;assumption].
  - destruct T as[i|i ty|u|c us|f a|A B|A B|A a B|lit|sn i e];try discriminate.
    inversion hf;subst;cbn[B.stripPis length]in hs.
    destruct(B.stripPis(length xs)B)as[[fs tail]|]eqn:hb;try discriminate.
    inversion hs;subst ds tail;cbn[WellDenoted]in hw;destruct hw as[hwA[hA[hwB hB]]].
    cbn[HM.consList];eapply ih;[exact hb|eassumption|apply hwB;assumption|apply hB;assumption].
Qed.
Lemma parameters_read:forall phi xs rho,
  map(interp cv env phi(HM.consList xs rho))(structPsAt 0(length xs))=xs.
Proof.
  intros phi xs rho;unfold structPsAt;rewrite map_map.
  transitivity(map(fun i=>nth i xs pt)(seq 0(length xs)));[|apply FormerReplacementReading.map_seq_nth].
  apply map_ext_in;intros i hi;apply in_seq in hi;cbn[interp Nat.add].
  apply BlockParameterValues.consList_nth;lia.
Qed.
Theorem member:forall c ctor np T former caps ds,
  Env_find env c=Some(CICtor ctor np 0)->Env_find env T=Some(CIInd former caps)->
  cv_lparams ctor=cv_lparams former->
  B.stripPis np(cv_type ctor)=Some(ds,mkAppN(EConst T(map LParam(cv_lparams ctor)))(structPsAt 0 np))->
  forall phi rho us args,length args=np->
  WellDenoted cv env phi rho(mkAppN(EConst c us)args)->
  interp cv env phi rho(mkAppN(EConst c us)args)<>pt->
  WellDenoted cv env phi rho(mkAppN(EConst T us)args) /\
  IsTy(interp cv env phi rho(mkAppN(EConst T us)args)) /\
  interp cv env phi rho(mkAppN(EConst c us)args) ∈ˢ interp cv env phi rho(mkAppN(EConst T us)args).
Proof.
  intros c ctor np T former caps ds hc hT hl hs phi rho us args hn hw hne.
  destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi args(EConst c us)rho hw)as[hwc[hargs hslots]].
  destruct hwc as[ci[hci hlen]];rewrite hc in hci;inversion hci;subst ci;cbn[toConstantVal]in hlen.
  destruct(@em_type_ok V ST env model c(CICtor ctor np 0)hc phi rho us hlen)as[hwty[hty hmem]].
  cbn[toConstantVal]in hwty,hty,hmem.
  rewrite(@WellDenoted_instL V ST cv(em_cval_congr model))in hwty.
  rewrite(@interp_instL V ST cv(em_cval_congr model))in hty,hmem.
  rewrite SpineModel.interp_apps in hne.
  destruct(@SpineModel.typed_spine_fits V ST cv env(Level_substFn phi(cv_lparams ctor)us)
    (map(interp cv env phi rho)args)(interp cv env phi rho(EConst c us))rho(cv_type ctor)
    hslots hne ltac:(rewrite length_map,hn;eapply arity;exact hs)hwty hmem)as[rest[hfit hm]].
  destruct(fit_tail _ _ _ _ _ _ _ ltac:(rewrite length_map,hn;exact hs)hfit hwty hty)as[hr[hwr htr]].
  rewrite hr in hm;clear hr rest hfit.
  set(xs:=map(interp cv env phi rho)args)in *.
  assert(hxs:length xs=np)by(unfold xs;rewrite length_map;exact hn).
  assert(hvals:map(interp cv env(Level_substFn phi(cv_lparams ctor)us)(HM.consList xs rho))(structPsAt 0 np)=xs).
  { rewrite <-hxs;apply parameters_read. }
  assert(hhead:interp cv env(Level_substFn phi(cv_lparams ctor)us)(HM.consList xs rho)(EConst T(map LParam(cv_lparams ctor)))=
    interp cv env phi rho(EConst T us)).
  { symmetry;apply(UniverseRuleReading.constant env model T(CIInd former caps)(cv_lparams ctor)phi us rho(HM.consList xs rho)hT);cbn[toConstantVal];symmetry;exact hl. }
  destruct(@SpineModel.wellDenoted_spine_inv V ST cv env(Level_substFn phi(cv_lparams ctor)us)
    (structPsAt 0 np)(EConst T(map LParam(cv_lparams ctor)))(HM.consList xs rho)hwr)as[_[_ hst]].
  rewrite hvals,hhead in hst.
  rewrite SpineModel.interp_apps,hvals,hhead in htr,hm.
  split.
  - apply(@SpineModel.wellDenoted_spine_of_slots V ST cv env phi args(EConst T us)rho).
    + exists(CIInd former caps);split;[exact hT|cbn[toConstantVal];rewrite <-hl;exact hlen].
    + exact hargs.
    + exact hst.
  - rewrite !SpineModel.interp_apps;split;assumption.
Qed.
End Typing.
End NullaryConstructorTyping.
Print Assumptions NullaryConstructorTyping.member.
