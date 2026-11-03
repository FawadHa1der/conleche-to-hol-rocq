(** Actual curried inductive values ignore undeclared universe names when
    their defining syntax passes the declared-level guards. This is needed
    because legacy semantic constant application restricts valuations to
    the declaration's own parameter names, even for an identity instance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity BlockHoleFacts OpenSyntaxFacts FlatBlockAccess
  InductiveValueTransfer CurriedValueTransfer CurriedFormerInstall CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module DeclaredValueLevels.
Definition FieldsDefined ks fs:=forall e,In e fs->allLevelParamsDefined ks e=true.
Record Support ks(ctx:BlockPositivity.NestCtx)(ids:nat->list Expr)
    (data:nat->list FlatBlockAccessibility.CtorDatum)(pds:list Expr):Prop:={
  support_parameters:FieldsDefined ks pds;
  support_indices:forall m,m<length(BlockPositivity.ctxNames ctx)->FieldsDefined ks(ids m);
  support_fields:forall m,m<length(BlockPositivity.ctxNames ctx)->forall fs,
    In fs(FlatBlockAccessibility.fields ctx data m)->FieldsDefined ks fs;
  support_results:forall m,m<length(BlockPositivity.ctxNames ctx)->forall j,
    FieldsDefined ks(nth j(FlatBlockAccessibility.results ctx data m)[])
}.
Lemma level_identity:forall ks l,Level_allParamsDefined ks l=true->forall phi,
  Level_eval(Level_substFn phi ks(map LParam ks))l=Level_eval phi l.
Proof.
  intros ks l hl phi;rewrite <-Level_eval_subst.
  rewrite <-(OpenSyntaxFacts.levelSubst_defined l ks(map LParam ks)ltac:(rewrite length_map;reflexivity)hl).
  rewrite BlockHoleFacts.levelSubst_identity;reflexivity.
Qed.
Lemma expression_identity:forall ks e,allLevelParamsDefined ks e=true->instL ks(map LParam ks)e=e.
Proof.
  intros ks e he;rewrite <-(OpenSyntaxFacts.instantiateLevels_defined e ks(map LParam ks)ltac:(rewrite length_map;reflexivity)he).
  apply BlockHoleFacts.instantiateLevels_identity.
Qed.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ks:list Name).
Hypothesis cval_congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Lemma expression_read:forall e,allLevelParamsDefined ks e=true->forall phi rho,
  interp cval env(Level_substFn phi ks(map LParam ks))rho e=interp cval env phi rho e.
Proof. intros e he phi rho;rewrite <-(interp_instL cval cval_congr env phi ks(map LParam ks)e rho),expression_identity by exact he;reflexivity. Qed.
Lemma fields_read:forall fs,FieldsDefined ks fs->forall phi,
  InductiveValueTransfer.FieldsEq C M H cval cval env env(Level_substFn phi ks(map LParam ks))phi fs.
Proof. intros fs hf phi e hi rho;apply expression_read;apply hf;exact hi. Qed.
Variables(ctx:BlockPositivity.NestCtx)(sort:Level)(isorts:nat->Level)(ids:nat->list Expr)
  (data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Hypothesis sort_defined:Level_allParamsDefined ks sort=true.
Hypothesis index_defined:forall q,q<length(BlockPositivity.ctxNames ctx)->Level_allParamsDefined ks(isorts q)=true.
Hypothesis syntax_defined:Support ks ctx ids data pds.
Theorem former_identity:forall phi m,m<length(BlockPositivity.ctxNames ctx)->
  CurriedFormerInstallation.curried C M H cval env(Level_substFn phi ks(map LParam ks))ctx
    (Level_eval(Level_substFn phi ks(map LParam ks))sort)
    (fun q=>Level_eval(Level_substFn phi ks(map LParam ks))(isorts q))ids data base pds m=
  CurriedFormerInstallation.curried C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base pds m.
Proof.
  intros phi m hm;rewrite(level_identity ks sort sort_defined phi);destruct syntax_defined as[hp hi hf hr].
  apply(CurriedValueTransfer.former_transfer C M H cval cval env env _ phi ctx(Level_eval phi sort)_ _ ids data).
  - intros q hq;apply level_identity;apply index_defined;exact hq.
  - intros q hq;apply fields_read;exact(hi q hq).
  - intros q hq fs hs;apply fields_read;exact(hf q hq fs hs).
  - intros q hq j;apply fields_read;exact(hr q hq j).
  - apply fields_read;exact hp.
  - exact hm.
Qed.
Theorem constructor_identity:forall phi m j,m<length(BlockPositivity.ctxNames ctx)->
  j<length(FlatBlockAccessibility.fields ctx data m)->
  CurriedConstructorInstallation.curried C M H cval env(Level_substFn phi ks(map LParam ks))ctx
    (Level_eval(Level_substFn phi ks(map LParam ks))sort)
    (fun q=>Level_eval(Level_substFn phi ks(map LParam ks))(isorts q))ids data base pds m j=
  CurriedConstructorInstallation.curried C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base pds m j.
Proof.
  intros phi m j hm hj;rewrite(level_identity ks sort sort_defined phi);destruct syntax_defined as[hp hi hf hr].
  apply(CurriedValueTransfer.constructor_transfer C M H cval cval env env _ phi ctx(Level_eval phi sort)_ _ ids data).
  - intros q hq;apply level_identity;apply index_defined;exact hq.
  - intros q hq;apply fields_read;exact(hi q hq).
  - intros q hq fs hs;apply fields_read;exact(hf q hq fs hs).
  - intros q hq jj;apply fields_read;exact(hr q hq jj).
  - apply fields_read;exact hp.
  - exact hm.
  - exact hj.
Qed.
End Values.
End DeclaredValueLevels.
Print Assumptions DeclaredValueLevels.constructor_identity.
