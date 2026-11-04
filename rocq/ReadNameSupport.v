(** Name support for the syntax positions actually interpreted by the
    set model. Free-variable annotations, let annotations and projection
    tags are erased by interpretation and impose no lookup obligation.
    Literals retain their explicit source signature guards. The transfer
    conclusions are unchanged equalities of the original interpretation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping ResolvedReading InductiveValueTransfer CurriedValueTransfer CurriedFormerInstall CurriedConstructorInstall FlatBlockAccess.
Import ListNotations.
Unset Implicit Arguments.
Module ReadNameSupport.
Import BlockInstallation BlockPositivity OpenTyping.
Fixpoint resolves env e:=match e with
  |EConst n _=>resolved env n
  |EApp a b|ELam a b|EForall a b=>resolves env a && resolves env b
  |ELet _ a b=>resolves env a && resolves env b
  |EProj _ _ e=>resolves env e
  |ELit l=>constsResolve env(ELit l)
  |_=>true end.
Lemma raw:forall e env,constsResolve env e=true->resolves env e=true.
Proof.
  induction e;intros env he;cbn[constsResolve resolves]in *;try reflexivity;try exact he.
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h12 h3];apply andb_true_iff in h12 as[h1 h2];rewrite IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;apply andb_true_iff in he;exact(proj2 he).
Qed.
Lemma close:forall e env d k,resolves env(closeN d k e)=resolves env e.
Proof.
  induction e;intros env d k;cbn[closeN resolves];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe2,IHe3;reflexivity.
Qed.
Lemma abstract:forall e env i k,resolves env(abstract1 e i k)=resolves env e.
Proof.
  induction e;intros env i k;cbn[abstract1 resolves];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe2,IHe3;try reflexivity.
  destruct(n =? i);reflexivity.
Qed.
Lemma instantiate:forall e env a k,resolves env e=true->resolves env a=true->resolves env(instantiate1 e a k)=true.
Proof.
  induction e;intros env a k he ha;cbn[instantiate1 resolves]in *;try reflexivity;try exact he.
  - destruct(n =? k);[exact ha|destruct(k <? n);reflexivity].
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h2 h3];rewrite IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma levels:forall e env ks us,resolves env(instantiateLevels ks us e)=resolves env e.
Proof.
  induction e;intros;cbn[instantiateLevels resolves];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe2,IHe3;reflexivity.
Qed.
Lemma extends:forall env env',ResolvedReading.LookupExt env env'->forall e,resolves env e=true->resolves env' e=true.
Proof.
  intros env env' hl e;induction e;intro he;cbn[resolves]in *;try reflexivity.
  - exact(ResolvedReading.resolved_extend _ _ hl _ he).
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe2,IHe3 by assumption;reflexivity.
  - exact(ResolvedReading.constsResolve_extend _ _ hl _ he).
  - apply IHe;exact he.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env).
Hypothesis lookup:ResolvedReading.LookupExt env env'.
Hypothesis values:ResolvedReading.ValuesExt cval cval' env.
Theorem reading:forall e,resolves env e=true->forall phi rho,
  interp cval' env' phi rho e=interp cval env phi rho e.
Proof.
  induction e;intros he phi rho;cbn[resolves]in he;cbn[interp];try reflexivity.
  - destruct(ResolvedReading.resolved_find _ _ he)as[ci hc];rewrite hc,(lookup _ _ hc);exact(values _ he _).
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1 by exact ha;apply lamV_congr;intros x hx;apply IHe2;exact hb.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1 by exact ha;apply piV_congr;intros x hx;apply IHe2;exact hb.
  - apply andb_true_iff in he as[ha hb];rewrite IHe2 by exact ha;apply IHe3;exact hb.
  - exact(ResolvedReading.interp_resolved cval cval' env env' lookup values(ELit l)he phi rho).
  - rewrite IHe by exact he;reflexivity.
Qed.
End Reading.
Definition Fields env fs:=forall e,In e fs->resolves env e=true.
Record Support(env:Env)(ctx:NestCtx)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(pds:list Expr):Prop:={
  parameters:Fields env pds;
  indices:forall m,m<length(ctxNames ctx)->Fields env(ids m);
  fields:forall m,m<length(ctxNames ctx)->forall fs,In fs(FlatBlockAccessibility.fields ctx data m)->Fields env fs;
  results:forall m,m<length(ctxNames ctx)->forall j,Fields env(nth j(FlatBlockAccessibility.results ctx data m)[])
}.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env).
Hypothesis lookup:ResolvedReading.LookupExt env env'.
Hypothesis values:ResolvedReading.ValuesExt cval cval' env.
Lemma fields_read:forall phi fs,Fields env fs->InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi fs.
Proof. intros phi fs hf e he rho;symmetry;exact(reading cval cval' env env' lookup values e(hf e he)phi rho). Qed.
Variables(ctx:NestCtx)(w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Hypothesis support:Support env ctx ids data pds.
Theorem former:forall phi m,m<length(ctxNames ctx)->
  CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m=
  CurriedFormerInstallation.curried C M H cval' env' phi ctx w u ids data base pds m.
Proof.
  intros phi m hm;destruct support as[hp hi hf hr].
  apply(CurriedValueTransfer.former_transfer C M H cval cval' env env' phi phi ctx w u u ids data).
  - intros;reflexivity.
  - intros q hq;apply fields_read;exact(hi q hq).
  - intros q hq fs hs;apply fields_read;exact(hf q hq fs hs).
  - intros q hq jj;apply fields_read;exact(hr q hq jj).
  - apply fields_read;exact hp.
  - exact hm.
Qed.
Theorem constructor:forall phi m j,m<length(ctxNames ctx)->j<length(FlatBlockAccessibility.fields ctx data m)->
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
End Values.
End ReadNameSupport.
Print Assumptions ReadNameSupport.reading.
Print Assumptions ReadNameSupport.former.
