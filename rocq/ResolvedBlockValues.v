(** Full inductive values are invariant under conservative assignments.
    The support premises concern only syntactic name resolution in actual
    parameter/index/normal-field/return expressions. They do not assume
    equality or membership of the constructed values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  BlockPositivity FlatBlockAccess CurriedFormerInstall CurriedConstructorInstall
  InductiveValueTransfer CurriedValueTransfer ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module ResolvedBlockValues.
Definition FieldsResolve env fs:=forall e,In e fs->BlockInstallation.constsResolve env e=true.
Record Support(env:Env)(ctx:BlockPositivity.NestCtx)(ids:nat->list Expr)
    (data:nat->list FlatBlockAccessibility.CtorDatum)(pds:list Expr):Prop:={
  support_parameters:FieldsResolve env pds;
  support_indices:forall m,m<length(BlockPositivity.ctxNames ctx)->FieldsResolve env(ids m);
  support_fields:forall m,m<length(BlockPositivity.ctxNames ctx)->forall fs,
    In fs(FlatBlockAccessibility.fields ctx data m)->FieldsResolve env fs;
  support_results:forall m,m<length(BlockPositivity.ctxNames ctx)->forall j,
    FieldsResolve env(nth j(FlatBlockAccessibility.results ctx data m)[])
}.
Lemma fieldsResolve_extend:forall env env',ResolvedReading.LookupExt env env'->forall fs,
  FieldsResolve env fs->FieldsResolve env' fs.
Proof. intros env env' hl fs hr e hi;exact(ResolvedReading.constsResolve_extend env env' hl e(hr e hi)). Qed.
Theorem support_extend:forall env env',ResolvedReading.LookupExt env env'->forall ctx ids data pds,
  Support env ctx ids data pds->Support env' ctx ids data pds.
Proof.
  intros env env' hl ctx ids data pds [hp hi hf hr];constructor.
  - exact(fieldsResolve_extend env env' hl pds hp).
  - intros m hm;exact(fieldsResolve_extend env env' hl(ids m)(hi m hm)).
  - intros m hm fs hs;exact(fieldsResolve_extend env env' hl fs(hf m hm fs hs)).
  - intros m hm j;exact(fieldsResolve_extend env env' hl _ (hr m hm j)).
Qed.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env).
Hypothesis lookup:ResolvedReading.LookupExt env env'.
Hypothesis values:ResolvedReading.ValuesExt cval cval' env.
Lemma fields_read:forall phi fs,FieldsResolve env fs->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi fs.
Proof.
  intros phi fs hr e hi rho;symmetry;
    exact(ResolvedReading.interp_resolved cval cval' env env' lookup values e(hr e hi)phi rho).
Qed.
Variables(ctx:BlockPositivity.NestCtx)(w:nat)(u:nat->nat)(ids:nat->list Expr)
  (data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Hypothesis support:Support env ctx ids data pds.
Theorem former_transfer:forall phi m,m<length(BlockPositivity.ctxNames ctx)->
  CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m=
  CurriedFormerInstallation.curried C M H cval' env' phi ctx w u ids data base pds m.
Proof.
  intros phi m hm;destruct support as[hp hi hf hr].
  apply(CurriedValueTransfer.former_transfer C M H cval cval' env env' phi phi ctx w u u ids data).
  - intros;reflexivity.
  - intros q hq;apply fields_read;exact(hi q hq).
  - intros q hq fs hs;apply fields_read;exact(hf q hq fs hs).
  - intros q hq j;apply fields_read;exact(hr q hq j).
  - apply fields_read;exact hp.
  - exact hm.
Qed.
Theorem constructor_transfer:forall phi m j,m<length(BlockPositivity.ctxNames ctx)->
  j<length(FlatBlockAccessibility.fields ctx data m)->
  CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j=
  CurriedConstructorInstallation.curried C M H cval' env' phi ctx w u ids data base pds m j.
Proof.
  intros phi m j hm hj;destruct support as[hp hi hf hr].
  apply(CurriedValueTransfer.constructor_transfer C M H cval cval' env env' phi phi ctx w u u ids data).
  - intros;reflexivity.
  - intros q hq;apply fields_read;exact(hi q hq).
  - intros q hq fs hs;apply fields_read;exact(hf q hq fs hs).
  - intros q hq jj;apply fields_read;exact(hr q hq jj).
  - apply fields_read;exact hp.
  - exact hm.
  - exact hj.
Qed.
End Transfer.
End ResolvedBlockValues.
Print Assumptions ResolvedBlockValues.constructor_transfer.
