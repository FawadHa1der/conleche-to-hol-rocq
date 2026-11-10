(** Value-level typing of saturated nullary constructors. Arguments are
    arbitrary semantic values with graded slots, including values supplied
    by declarations installed later; no old syntax representation is needed. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  HoleMono SpineModel NullaryConstructorTyping UniverseRuleReading SourceProjectionTypes.
Import ListNotations.
Unset Implicit Arguments.
Module NullaryConstructorValues.
Import BlockInstallation.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env).
Local Abbreviation cv:=(em_cval model).
Theorem member:forall c ctor np T former caps ds,
  Env_find env c=Some(CICtor ctor np 0)->Env_find env T=Some(CIInd former caps)->
  cv_lparams ctor=cv_lparams former->
  B.stripPis np(cv_type ctor)=Some(ds,mkAppN(EConst T(map LParam(cv_lparams ctor)))(structPsAt 0 np))->
  forall phi us xs,length us=length(cv_lparams ctor)->length xs=np->
  SpineModel.Slots(SourceProjectionTypes.head cv env phi c us)xs->
  SpineModel.apps(SourceProjectionTypes.head cv env phi c us)xs<>pt->
  SpineModel.Slots(SourceProjectionTypes.head cv env phi T us)xs /\
  IsTy(SpineModel.apps(SourceProjectionTypes.head cv env phi T us)xs) /\
  SpineModel.apps(SourceProjectionTypes.head cv env phi c us)xs ∈ˢ
    SpineModel.apps(SourceProjectionTypes.head cv env phi T us)xs.
Proof.
  intros c ctor np T former caps ds hc hT hl hs phi us xs hu hn hslots hne.
  set(rho:=fun _:nat=>@pt V ST).
  destruct(@em_type_ok V ST env model c(CICtor ctor np 0)hc phi rho us hu)as[hwty[hty hmem]].
  cbn[toConstantVal]in hwty,hty,hmem.
  rewrite(@WellDenoted_instL V ST cv(em_cval_congr model))in hwty.
  rewrite(@interp_instL V ST cv(em_cval_congr model))in hty,hmem.
  rewrite SourceProjectionTypes.head_rho in hmem.
  destruct(@SpineModel.typed_spine_fits V ST cv env(Level_substFn phi(cv_lparams ctor)us)
    xs(SourceProjectionTypes.head cv env phi c us)rho(cv_type ctor)hslots hne
    ltac:(rewrite hn;eapply NullaryConstructorTyping.arity;exact hs)hwty hmem)as[rest[hfit hm]].
  destruct(NullaryConstructorTyping.fit_tail env model xs _ rho _ ds _ rest
    ltac:(rewrite hn;exact hs)hfit hwty hty)as[hr[hwr htr]].
  rewrite hr in hm.
  assert(hvals:map(interp cv env(Level_substFn phi(cv_lparams ctor)us)(HM.consList xs rho))(structPsAt 0 np)=xs).
  { rewrite <-hn;apply NullaryConstructorTyping.parameters_read. }
  assert(hhead:interp cv env(Level_substFn phi(cv_lparams ctor)us)(HM.consList xs rho)(EConst T(map LParam(cv_lparams ctor)))=
    SourceProjectionTypes.head cv env phi T us).
  { symmetry;apply(UniverseRuleReading.constant env model T(CIInd former caps)(cv_lparams ctor)phi us rho(HM.consList xs rho)hT);
      cbn[toConstantVal];symmetry;exact hl. }
  destruct(SpineModel.wellDenoted_spine_inv cv env(Level_substFn phi(cv_lparams ctor)us)
    (structPsAt 0 np)(EConst T(map LParam(cv_lparams ctor)))(HM.consList xs rho)hwr)as[_[_ hst]].
  rewrite hvals,hhead in hst.
  rewrite SpineModel.interp_apps,hvals,hhead in htr,hm.
  exact(conj hst(conj htr hm)).
Qed.
End Values.
End NullaryConstructorValues.
Print Assumptions NullaryConstructorValues.member.
