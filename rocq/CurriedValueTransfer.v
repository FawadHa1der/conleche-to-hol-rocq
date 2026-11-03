(** Full former/constructor constants survive reading-preserving named
    assignments and pointwise equal universe valuations. No equality of
    valuation functions or additional extensionality axiom is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  HoleMono HoleFrame FlatBlockAccess FlatBlockValues InductiveValues InductiveValueTransfer
  CurriedFormerInstall CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module CurriedValueTransfer.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi phi':Name->nat)(ctx:BlockPositivity.NestCtx)
  (w:nat)(u u':nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(BlockPositivity.ctxNames ctx)).
Hypothesis index_levels:forall m,m<k->u m=u' m.
Hypothesis index_reads:forall m,m<k->InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi'(ids m).
Hypothesis field_reads:forall m,m<k->forall fs,In fs(FlatBlockAccessibility.fields ctx data m)->InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi' fs.
Hypothesis result_reads:forall m,m<k->forall j,InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi'(nth j(FlatBlockAccessibility.results ctx data m)[]).
Theorem former_transfer:forall base pds,InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi' pds->forall m,m<k->
  CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m=
  CurriedFormerInstallation.curried C M H cval' env' phi' ctx w u' ids data base pds m.
Proof.
  intros base pds hp m hm;unfold CurriedFormerInstallation.curried;apply(InductiveValueTransfer.holeFam_transfer C M H cval cval' env env' phi phi');[exact hp|intro i;reflexivity|].
  intro xs;apply(InductiveValueTransfer.former_transfer C M H cval cval' env env' phi phi' w k u u' ids _ (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data));assumption.
Qed.
Theorem constructor_transfer:forall base pds,InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi' pds->forall m j,m<k->j<length(FlatBlockAccessibility.fields ctx data m)->
  CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j=
  CurriedConstructorInstallation.curried C M H cval' env' phi' ctx w u' ids data base pds m j.
Proof.
  intros base pds hp m j hm hj;unfold CurriedConstructorInstallation.curried;apply(InductiveValueTransfer.holeFam_transfer C M H cval cval' env env' phi phi');[exact hp|intro i;reflexivity|].
  intro xs;apply(InductiveValueTransfer.constructor_transfer C M H cval cval' env env' phi phi' w k u u' ids _ (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data));assumption.
Qed.
End Transfer.
Section Levels.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:BlockPositivity.NestCtx)(sort:Level)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Hypothesis cval_congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Theorem former_phi_congr:forall phi phi',(forall n,phi n=phi' n)->forall m,m<length(BlockPositivity.ctxNames ctx)->
  CurriedFormerInstallation.curried C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base pds m=
  CurriedFormerInstallation.curried C M H cval env phi' ctx(Level_eval phi' sort)(fun q=>Level_eval phi'(isorts q))ids data base pds m.
Proof.
  intros phi phi' he m hm;rewrite(Level_eval_phi_congr phi phi' sort he);apply former_transfer;try exact hm.
  - intros;apply Level_eval_phi_congr;exact he.
  - intros q hq e hi rho;apply interp_phi_congr;assumption.
  - intros q hq fs hf e hi rho;apply interp_phi_congr;assumption.
  - intros q hq j e hi rho;apply interp_phi_congr;assumption.
  - intros e hi rho;apply interp_phi_congr;assumption.
Qed.
Theorem constructor_phi_congr:forall phi phi',(forall n,phi n=phi' n)->forall m j,
  m<length(BlockPositivity.ctxNames ctx)->j<length(FlatBlockAccessibility.fields ctx data m)->
  CurriedConstructorInstallation.curried C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base pds m j=
  CurriedConstructorInstallation.curried C M H cval env phi' ctx(Level_eval phi' sort)(fun q=>Level_eval phi'(isorts q))ids data base pds m j.
Proof.
  intros phi phi' he m j hm hj;rewrite(Level_eval_phi_congr phi phi' sort he);apply constructor_transfer;try assumption.
  - intros;apply Level_eval_phi_congr;exact he.
  - intros q hq e hi rho;apply interp_phi_congr;assumption.
  - intros q hq fs hf e hi rho;apply interp_phi_congr;assumption.
  - intros q hq jj e hi rho;apply interp_phi_congr;assumption.
  - intros e hi rho;apply interp_phi_congr;assumption.
Qed.
End Levels.
End CurriedValueTransfer.
Print Assumptions CurriedValueTransfer.constructor_phi_congr.
