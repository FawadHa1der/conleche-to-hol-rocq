(** Constructed family values depend only on their actual declared universe
    names. In particular, source-preserving constructor instantiation and
    a recursor's restricted valuation may differ elsewhere without changing
    either the former or its constructor values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity FlatBlockAccess CurriedFormerInstall CurriedConstructorInstall
  CurriedValueTransfer DeclaredValueLevels SourceLevelSupport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeclaredValueAgreement.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ks:list Name)(ctx:BlockPositivity.NestCtx)
  (sort:Level)(isorts:nat->Level)(ids:nat->list Expr)
  (data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Local Abbreviation cval:=(em_cval model).
Hypothesis sort_defined:Level_allParamsDefined ks sort=true.
Hypothesis index_defined:forall q,q<length(BlockPositivity.ctxNames ctx)->Level_allParamsDefined ks(isorts q)=true.
Hypothesis syntax_defined:DeclaredValueLevels.Support ks ctx ids data pds.
Theorem former:forall phi psi,(forall n,In n ks->phi n=psi n)->forall m,m<length(BlockPositivity.ctxNames ctx)->
  CurriedFormerInstallation.curried C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base pds m=
  CurriedFormerInstallation.curried C M H cval env psi ctx(Level_eval psi sort)(fun q=>Level_eval psi(isorts q))ids data base pds m.
Proof.
  intros phi psi he m hm.
  transitivity(CurriedFormerInstallation.curried C M H cval env(Level_substFn phi ks(map LParam ks))ctx
    (Level_eval(Level_substFn phi ks(map LParam ks))sort)
    (fun q=>Level_eval(Level_substFn phi ks(map LParam ks))(isorts q))ids data base pds m).
  - symmetry;exact(DeclaredValueLevels.former_identity C M H cval env ks(em_cval_congr model)ctx sort isorts ids data base pds
      sort_defined index_defined syntax_defined phi m hm).
  - transitivity(CurriedFormerInstallation.curried C M H cval env(Level_substFn psi ks(map LParam ks))ctx
      (Level_eval(Level_substFn psi ks(map LParam ks))sort)
      (fun q=>Level_eval(Level_substFn psi ks(map LParam ks))(isorts q))ids data base pds m).
    + exact(CurriedValueTransfer.former_phi_congr C M H cval env ctx sort isorts ids data base pds(em_cval_congr model)
        _ _ (SourceLevelSupport.restrict_congr ks phi psi he)m hm).
    + exact(DeclaredValueLevels.former_identity C M H cval env ks(em_cval_congr model)ctx sort isorts ids data base pds
        sort_defined index_defined syntax_defined psi m hm).
Qed.
Theorem constructor:forall phi psi,(forall n,In n ks->phi n=psi n)->forall m j,
  m<length(BlockPositivity.ctxNames ctx)->j<length(FlatBlockAccessibility.fields ctx data m)->
  CurriedConstructorInstallation.curried C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base pds m j=
  CurriedConstructorInstallation.curried C M H cval env psi ctx(Level_eval psi sort)(fun q=>Level_eval psi(isorts q))ids data base pds m j.
Proof.
  intros phi psi he m j hm hj.
  transitivity(CurriedConstructorInstallation.curried C M H cval env(Level_substFn phi ks(map LParam ks))ctx
    (Level_eval(Level_substFn phi ks(map LParam ks))sort)
    (fun q=>Level_eval(Level_substFn phi ks(map LParam ks))(isorts q))ids data base pds m j).
  - symmetry;exact(DeclaredValueLevels.constructor_identity C M H cval env ks(em_cval_congr model)ctx sort isorts ids data base pds
      sort_defined index_defined syntax_defined phi m j hm hj).
  - transitivity(CurriedConstructorInstallation.curried C M H cval env(Level_substFn psi ks(map LParam ks))ctx
      (Level_eval(Level_substFn psi ks(map LParam ks))sort)
      (fun q=>Level_eval(Level_substFn psi ks(map LParam ks))(isorts q))ids data base pds m j).
    + exact(CurriedValueTransfer.constructor_phi_congr C M H cval env ctx sort isorts ids data base pds(em_cval_congr model)
        _ _ (SourceLevelSupport.restrict_congr ks phi psi he)m j hm hj).
    + exact(DeclaredValueLevels.constructor_identity C M H cval env ks(em_cval_congr model)ctx sort isorts ids data base pds
        sort_defined index_defined syntax_defined psi m j hm hj).
Qed.
End Values.
End SourceDeclaredValueAgreement.
Print Assumptions SourceDeclaredValueAgreement.former.
Print Assumptions SourceDeclaredValueAgreement.constructor.
