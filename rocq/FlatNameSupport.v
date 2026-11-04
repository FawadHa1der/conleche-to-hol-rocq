(** The flat positivity derivation removes all interpreted references to
    member constants. Resolution of normalization results follows from a
    separate syntactic preservation premise; semantic reduction alone is
    deliberately not used to infer it. Literal signature support is tracked
    separately because the source occurrence test does not inspect literals. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosDeriv FieldWalkFacts
  ReadNameSupport OpenSyntaxFacts OpenTyping FlatTeleAcc FlatBlockAccess.
Import ListNotations.
Unset Implicit Arguments.
Module FlatNameSupport.
Import BlockInstallation BlockPositivity ReadNameSupport.
Fixpoint avoids names e:=match e with
  |EConst n _=>negb(Name_mem n names)
  |EApp a b|ELam a b|EForall a b=>avoids names a && avoids names b
  |ELet _ a b=>avoids names a && avoids names b
  |EProj _ _ a=>avoids names a
  |_=>true end.
Fixpoint literals env e:=match e with
  |ELit l=>constsResolve env(ELit l)
  |EApp a b|ELam a b|EForall a b=>literals env a && literals env b
  |ELet _ a b=>literals env a && literals env b
  |EProj _ _ a=>literals env a
  |_=>true end.
Lemma avoids_occ:forall e names lo hi,nestOcc names lo hi e=false->avoids names e=true.
Proof.
  induction e;intros names lo hi hn;cbn[nestOcc avoids]in *;try reflexivity.
  - rewrite hn;reflexivity.
  - apply orb_false_iff in hn as[ha hb];rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb);reflexivity.
  - apply orb_false_iff in hn as[ha hb];rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb);reflexivity.
  - apply orb_false_iff in hn as[ha hb];rewrite(IHe1 _ _ _ ha),(IHe2 _ _ _ hb);reflexivity.
  - apply orb_false_iff in hn as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite(IHe2 _ _ _ hb),(IHe3 _ _ _ hc);reflexivity.
  - exact(IHe _ _ _ hn).
Qed.
Lemma avoids_abstract:forall e names i k,avoids names(abstract1 e i k)=avoids names e.
Proof.
  induction e;intros;cbn[abstract1 avoids];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe2,IHe3;try reflexivity.
  destruct(n =? i);reflexivity.
Qed.
Lemma avoids_close:forall e names d k,avoids names(closeN d k e)=avoids names e.
Proof.
  induction e;intros;cbn[closeN avoids];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe2,IHe3;reflexivity.
Qed.
Lemma avoids_app:forall e names,avoids names e=avoids names(getAppFn e) && forallb(avoids names)(getAppArgs e).
Proof.
  induction e;intro names;cbn[getAppFn getAppArgs avoids];try rewrite andb_true_r;try reflexivity.
  rewrite forallb_app;cbn[forallb];rewrite andb_true_r,(IHe1 names),andb_assoc;reflexivity.
Qed.
Lemma resolves_args:forall e env,resolves env e=true->forallb(resolves env)(getAppArgs e)=true.
Proof.
  induction e;intros env he;cbn[getAppArgs];try reflexivity.
  cbn[resolves]in he;apply andb_true_iff in he as[ha hb].
  rewrite forallb_app;cbn[forallb];rewrite(IHe1 _ ha),hb;reflexivity.
Qed.
Lemma literals_of_resolves:forall e env,resolves env e=true->literals env e=true.
Proof.
  induction e;intros env he;cbn[resolves literals]in *;try reflexivity;try exact he.
  all:try(apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity).
  - apply andb_true_iff in he as[ha hb];rewrite IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;exact he.
Qed.
Theorem pullback:forall e env0 env1 names,
  (forall n,Name_mem n names=false->resolved env1 n=true->resolved env0 n=true)->
  resolves env1 e=true->avoids names e=true->literals env0 e=true->resolves env0 e=true.
Proof.
  induction e;intros env0 env1 names hb he hn hl;cbn[resolves avoids literals]in *;try reflexivity;try exact hl.
  - apply hb;[apply negb_true_iff in hn;exact hn|exact he].
  - apply andb_true_iff in he as[he1 he2];apply andb_true_iff in hn as[hn1 hn2];apply andb_true_iff in hl as[hl1 hl2].
    rewrite(IHe1 _ _ _ hb he1 hn1 hl1),(IHe2 _ _ _ hb he2 hn2 hl2);reflexivity.
  - apply andb_true_iff in he as[he1 he2];apply andb_true_iff in hn as[hn1 hn2];apply andb_true_iff in hl as[hl1 hl2].
    rewrite(IHe1 _ _ _ hb he1 hn1 hl1),(IHe2 _ _ _ hb he2 hn2 hl2);reflexivity.
  - apply andb_true_iff in he as[he1 he2];apply andb_true_iff in hn as[hn1 hn2];apply andb_true_iff in hl as[hl1 hl2].
    rewrite(IHe1 _ _ _ hb he1 hn1 hl1),(IHe2 _ _ _ hb he2 hn2 hl2);reflexivity.
  - apply andb_true_iff in he as[he1 he2];apply andb_true_iff in hn as[hn1 hn2];apply andb_true_iff in hl as[hl1 hl2].
    rewrite(IHe2 _ _ _ hb he1 hn1 hl1),(IHe3 _ _ _ hb he2 hn2 hl2);reflexivity.
  - exact(IHe _ _ _ hb he hn hl).
Qed.
Lemma raw_abstract:forall e env i k,constsResolve env e=true->constsResolve env(abstract1 e i k)=true.
Proof.
  induction e;intros env i k he;cbn[abstract1 constsResolve]in *;try reflexivity;try exact he.
  - destruct(n =? i);[reflexivity|exact he].
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply andb_true_iff in he as[hn ha];rewrite hn,IHe by assumption;reflexivity.
Qed.
Section Flat.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(prog:list NestHole).
Theorem flat_avoids:forall d kb e kind nf,FlatPositivity.FlatD ops env ctx prog d kb e kind nf->avoids(ctxNames ctx)nf=true.
Proof.
  intros d kb e kind nf hd;induction hd.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:ho;eapply avoids_occ;eassumption.
  - cbn[avoids];rewrite avoids_abstract,IHhd,(avoids_occ _ _ _ _ H1);reflexivity.
  - rewrite avoids_app,H1;cbn[avoids];apply forallb_forall;intros x hx.
    apply forallb_forall with(x:=x)in H3;[|exact hx];apply negb_true_iff in H3;eapply avoids_occ;exact H3.
Qed.
Hypothesis whnf:forall d e nf,opWhnf ops env d e=ret nf->constsResolve env e=true->constsResolve env nf=true.
Theorem flat_raw:forall d kb e kind nf,FlatPositivity.FlatD ops env ctx prog d kb e kind nf->
  constsResolve env e=true->constsResolve env nf=true.
Proof.
  intros d kb e kind nf hd;induction hd;intro he.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[eapply whnf;eassumption|exact he].
  - pose proof(whnf _ _ _ H he)as hw;cbn[constsResolve]in hw;apply andb_true_iff in hw as[ha hb].
    cbn[constsResolve];rewrite ha;apply raw_abstract,IHhd.
    apply OpenSyntaxFacts.instantiate1_resolves;[exact hb|exact ha].
  - eapply whnf;eassumption.
Qed.
Theorem flat:forall d kb e kind nf,FlatPositivity.FlatD ops env ctx prog d kb e kind nf->
  constsResolve env e=true->resolves env nf=true /\ avoids(ctxNames ctx)nf=true.
Proof. intros;split;[apply ReadNameSupport.raw;eapply flat_raw;eassumption|eapply flat_avoids;eassumption]. Qed.
Theorem fields_raw:forall n dep e kinds ads nds rest,
  ConstructorFieldWalk.FieldsD ops env ctx prog n dep e kinds ads nds rest->constsResolve env e=true->
  forallb(constsResolve env)nds=true /\ forallb(avoids(ctxNames ctx))nds=true /\ constsResolve env rest=true.
Proof.
  intros n dep e kinds ads nds rest hd;induction hd;intro he;[auto|].
  cbn[constsResolve]in he;apply andb_true_iff in he as[ha hb].
  pose proof(flat_raw _ _ _ _ _ H ha)as hn;pose proof(flat_avoids _ _ _ _ _ H)as hv.
  destruct(IHhd(OpenSyntaxFacts.instantiate1_resolves env b(EFVar dep a)0 hb ha))as[hns[hvs hr]].
  cbn[forallb];rewrite hn,hv,hns,hvs;auto.
Qed.
Theorem fields:forall n dep e kinds ads nds rest,
  ConstructorFieldWalk.FieldsD ops env ctx prog n dep e kinds ads nds rest->constsResolve env e=true->
  forallb(resolves env)nds=true /\ forallb(avoids(ctxNames ctx))nds=true /\ resolves env rest=true.
Proof.
  intros n dep e kinds ads nds rest hd he;destruct(fields_raw _ _ _ _ _ _ _ hd he)as[hn[ha hr]].
  split;[|split;[exact ha|apply ReadNameSupport.raw;exact hr]].
  apply forallb_forall;intros a hh;apply ReadNameSupport.raw;eapply forallb_forall;eauto.
Qed.
End Flat.
End FlatNameSupport.
Print Assumptions FlatNameSupport.flat.
Print Assumptions FlatNameSupport.fields.
