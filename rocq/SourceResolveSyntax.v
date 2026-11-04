(** Raw constant-resolution support is preserved by the source expression
    operations. Unlike semantic reduction, these facts also control names
    occurring under empty domains and in erased annotations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts ListInstantiation BulkFold CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolveSyntax.
Import BlockInstallation BlockPositivity.
Definition R env e:=constsResolve env e=true.
Lemma levels:forall e env ks us,constsResolve env(instantiateLevels ks us e)=constsResolve env e.
Proof.
  induction e;intros;cbn[instantiateLevels constsResolve];try reflexivity;
    try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity.
Qed.
Lemma abstract:forall e env i k,R env e->R env(abstract1 e i k).
Proof.
  induction e;intros env i k he;cbn[R abstract1 constsResolve]in *;try reflexivity;try exact he.
  - destruct(n=?i);[reflexivity|exact he].
  - apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in he as[ha hb];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];apply andb_true_iff;split;[apply andb_true_iff;split;[apply IHe1|apply IHe2]|apply IHe3];assumption.
  - apply andb_true_iff in he as[hn he];apply andb_true_iff;split;[exact hn|apply IHe;assumption].
Qed.
Lemma instantiate:forall env e v k,R env e->R env v->R env(instantiate1 e v k).
Proof. exact OpenSyntaxFacts.instantiate1_resolves. Qed.
Lemma bulk:forall e xs env k,R env e->Forall(R env)xs->R env(ListInstantiation.instantiateList e xs k).
Proof.
  intros e xs;revert e;induction xs as[|a xs ih];intros e env k he hx;[exact he|].
  inversion hx;subst;rewrite BulkFold.cons;apply instantiate;[apply ih;assumption|assumption].
Qed.
Lemma app:forall env f a,R env(EApp f a)<->R env f /\R env a.
Proof. intros;apply andb_true_iff. Qed.
Lemma head:forall e env,R env e->R env(getAppFn e).
Proof. induction e;intros env he;try exact he;apply IHe1;exact(proj1(proj1(app env e1 e2)he)). Qed.
Lemma args:forall e env,R env e->Forall(R env)(getAppArgs e).
Proof.
  induction e;intros env he;try constructor.
  apply app in he as[hf ha];cbn[getAppArgs];apply Forall_app;split;[apply IHe1;exact hf|constructor;[exact ha|constructor]].
Qed.
Lemma apps:forall xs env f,R env f->Forall(R env)xs->R env(mkAppN f xs).
Proof.
  induction xs as[|a xs ih];intros env f hf hx;[exact hf|].
  inversion hx;subst;apply ih;[apply app;auto|assumption].
Qed.
Lemma first:forall xs env n,Forall(R env)xs->Forall(R env)(firstn n xs).
Proof. intros xs env n;revert xs;induction n;intros xs hx;[constructor|destruct xs;[constructor|inversion hx;subst;constructor;[assumption|apply IHn;assumption]]]. Qed.
Lemma skip:forall xs env n,Forall(R env)xs->Forall(R env)(skipn n xs).
Proof. intros xs env n;revert xs;induction n;intros xs hx;[exact hx|destruct xs;[constructor|inversion hx;subst;apply IHn;assumption]]. Qed.
Lemma nth:forall xs env n,Forall(R env)xs->R env(List.nth n xs(EBVar 0)).
Proof. induction xs;intros env n hx;destruct n;try reflexivity;inversion hx;subst;[assumption|apply IHxs;assumption]. Qed.
Definition Types env:=forall c ci,Env_find env c=Some ci->R env(cv_type(toConstantVal ci)).
Definition Values env:=forall c cv v hint,Env_find env c=Some(CIDefn cv v hint)->R env v.
Definition Rules env:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->Forall(fun rule=>R env(rr_rhs rule))rules.
Definition Projections env:=forall n i entry,Env_findProj env n i=Some entry->R env(pe_body entry).
Definition EtaHeads env:=forall c cv caps,Env_find env c=Some(CIInd cv caps)->resolved env(caps_etaCtor caps)=true.
Record Calls env(r:CoreReduction.Calls):Prop:={
  core:forall cheap d e v,R env e->CoreReduction.whnfCore r cheap env d e=ret v->R env v;
  normal:forall d e v,R env e->CoreReduction.whnf r env d e=ret v->R env v;
  full:forall d e v,R env e->CoreReduction.infer r env d e=ret v->R env v;
  io:forall d e v,R env e->CoreReduction.inferIO r env d e=ret v->R env v
}.
End SourceResolveSyntax.
Print Assumptions SourceResolveSyntax.bulk.
Print Assumptions SourceResolveSyntax.apps.
