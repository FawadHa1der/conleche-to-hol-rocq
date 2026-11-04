(** Raw stored-syntax support under environment growth. Name presence is
    sufficient here, so replacing rule-less recursor placeholders by final
    stored recursors does not require equality of their records. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Semantics EnvExtend BlockInstall SourceValues SourceResolveSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolveStored.
Import BlockInstallation SourceResolveSyntax.
Definition Names env env':=forall n,resolved env n=true->resolved env' n=true.
Lemma expression:forall env env',Names env env'->forall e,R env e->R env' e.
Proof.
  intros env env' names e;induction e;intro he;unfold R in *;cbn[constsResolve]in *;try reflexivity;try exact(IHe he).
  - exact(names n he).
  - apply andb_true_iff in he as[ha hb];rewrite(IHe1 ha),(IHe2 hb);reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite(IHe1 ha),(IHe2 hb);reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite(IHe1 ha),(IHe2 hb);reflexivity.
  - repeat rewrite andb_true_iff in he;destruct he as[[ha hb]hc];rewrite(IHe1 ha),(IHe2 hb),(IHe3 hc);reflexivity.
  - destruct l;apply forallb_forall;intros c hc;apply names;exact(proj1(forallb_forall _ _)he c hc).
  - apply andb_true_iff in he as[hn he];rewrite(names n hn),(IHe he);reflexivity.
Qed.
Lemma cons_names:forall env ci,Names env(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci n hr;unfold resolved,Env_find in *;cbn[env_consts find_const];
    destruct(Name_eqb(ci_name ci)n);[reflexivity|exact hr].
Qed.
Lemma same_names:forall env env',env_consts env'=env_consts env->Names env env'.
Proof. intros env env' he n hn;unfold resolved,Env_find in *;rewrite he;exact hn. Qed.
Definition Info env ci:=R env(cv_type(toConstantVal ci)) /\
  (forall v,const_value ci=Some v->R env v) /\
  match ci with CIRec _ _ _ rules=>Forall(fun rule=>R env(rr_rhs rule))rules|_=>True end.
Definition Stored env:=Forall(Info env)(env_consts env).
Lemma info_names:forall env env',Names env env'->forall ci,Info env ci->Info env' ci.
Proof.
  intros env env' names ci[ht[hv hr]];split;[exact(expression env env' names _ ht)|split].
  - intros v he;exact(expression env env' names v(hv v he)).
  - destruct ci;try exact I;apply Forall_forall;intros rule hin;exact(expression env env' names _(proj1(Forall_forall _ _)hr rule hin)).
Qed.
Theorem cons:forall env ci,Stored env->Info env ci->Stored(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci old checked;constructor.
  - exact(info_names env _(cons_names env ci)ci checked).
  - eapply Forall_impl;[|exact old];intros c hc;exact(info_names env _(cons_names env ci)c hc).
Qed.
Theorem batch:forall env env' entries,Names env env'->env_consts env'=entries++env_consts env->
  Stored env->Forall(Info env')entries->Stored env'.
Proof.
  intros env env' entries names shape old added;unfold Stored;rewrite shape;apply Forall_app;split;[exact added|].
  eapply Forall_impl;[|exact old];intros c hc;exact(info_names env env' names c hc).
Qed.
Theorem tables:forall env tables,Stored env->Stored(mkEnv(env_consts env)tables).
Proof.
  intros env tables old;eapply Forall_impl;[|exact old];intros c hc;apply(info_names env _);[apply same_names;reflexivity|exact hc].
Qed.
Theorem lookup:forall env,Stored env->forall c ci,Env_find env c=Some ci->Info env ci.
Proof. intros env stored c ci hf;exact(proj1(Forall_forall _ _)stored ci(proj1(@Env_find_In env c ci hf))). Qed.
Theorem types:forall env,Stored env->Types env.
Proof. intros env h c ci hf;exact(proj1(lookup env h c ci hf)). Qed.
Theorem values:forall env,Stored env->Values env.
Proof. intros env h c cv v hint hf;exact(proj1(proj2(lookup env h c(CIDefn cv v hint)hf))v eq_refl). Qed.
Theorem rules:forall env,Stored env->Rules env.
Proof. intros env h c cv mi rp rs hf;exact(proj2(proj2(lookup env h c(CIRec cv mi rp rs)hf))). Qed.
Lemma empty:Stored Env_empty.
Proof. constructor. Qed.
Theorem checked_definition:forall ops env cv value hint,
  checkConstantVal ops env cv=ret tt->SourceValues.checkValue ops env cv value=ret tt->Info env(CIDefn cv value hint).
Proof.
  intros ops env cv value hint hc hv.
  destruct(checkConstantVal_inv ops env cv hc)as[_[_[_[_[_[_[ht _]]]]]]].
  destruct(SourceValues.value_inv ops env cv value hv)as[_[_[_[hvalue _]]]].
  split;[exact ht|split;[intros v he;inversion he;subst;exact hvalue|exact I]].
Qed.
Theorem checked_axiom:forall ops env cv,checkConstantVal ops env cv=ret tt->Info env(CIAxiom cv).
Proof.
  intros ops env cv hc;destruct(checkConstantVal_inv ops env cv hc)as[_[_[_[_[_[_[ht _]]]]]]].
  split;[exact ht|split;[intros v he;discriminate|exact I]].
Qed.
Theorem checked_theorem:forall ops env cv,checkConstantVal ops env cv=ret tt->Info env(CIThm cv).
Proof.
  intros ops env cv hc;destruct(checkConstantVal_inv ops env cv hc)as[_[_[_[_[_[_[ht _]]]]]]].
  split;[exact ht|split;[intros v he;discriminate|exact I]].
Qed.
End SourceResolveStored.
Print Assumptions SourceResolveStored.batch.
Print Assumptions SourceResolveStored.checked_definition.
