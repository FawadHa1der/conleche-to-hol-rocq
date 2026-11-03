(** Readings depend only on constants resolved in their source environment.
    Unlike WellDenoted transport, this applies to the arbitrary candidate
    tuple frames used while constructing the least fixed point. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module ResolvedReading.
Import BlockInstallation.
Module B:=InductiveBlocks.
Definition LookupExt(env env':Env):=forall c ci,Env_find env c=Some ci->Env_find env' c=Some ci.
Lemma resolved_find:forall env c,resolved env c=true->exists ci,Env_find env c=Some ci.
Proof. intros env c hr;unfold resolved,isSome in hr;destruct(Env_find env c)as[ci|]eqn:he;[exists ci;reflexivity|discriminate]. Qed.
Lemma resolved_extend:forall env env',LookupExt env env'->forall c,resolved env c=true->resolved env' c=true.
Proof. intros env env' hl c hr;destruct(resolved_find env c hr)as[ci hc];unfold resolved;rewrite(hl c ci hc);reflexivity. Qed.
Lemma constsResolve_extend:forall env env',LookupExt env env'->forall e,constsResolve env e=true->constsResolve env' e=true.
Proof.
  intros env env' hl e;induction e;intro he;cbn[constsResolve]in he|-*;try reflexivity;try(apply IHe;exact he).
  - apply resolved_extend with(env:=env);assumption.
  - apply andb_true_iff in he as[h1 h2];rewrite(IHe1 h1),(IHe2 h2);reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(IHe1 h1),(IHe2 h2);reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(IHe1 h1),(IHe2 h2);reflexivity.
  - apply andb_true_iff in he as[h12 h3];apply andb_true_iff in h12 as[h1 h2];rewrite(IHe1 h1),(IHe2 h2),(IHe3 h3);reflexivity.
  - destruct l;apply forallb_forall;intros c hc;apply(resolved_extend env env' hl);eapply forallb_forall;eauto.
  - apply andb_true_iff in he as[hn he];rewrite(IHe he),(resolved_extend env env' hl n hn);reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env).
Definition ValuesExt:=forall c,resolved env c=true->forall psi,cval' c psi=cval c psi.
Hypothesis lookup:LookupExt env env'.
Hypothesis values:ValuesExt.
Lemma literalParams_eq:forall c,resolved env c=true->literalLevelParams env' c=literalLevelParams env c.
Proof. intros c hr;destruct(resolved_find env c hr)as[ci hc];unfold literalLevelParams;rewrite hc,(lookup c ci hc);reflexivity. Qed.
Lemma natLit_read:forall phi n,resolved env natZeroName=true->resolved env natSuccName=true->
  interp_natLit cval' phi n=interp_natLit cval phi n.
Proof. intros phi n h0 hs;induction n;cbn[interp_natLit];rewrite values by assumption;[reflexivity|rewrite IHn;reflexivity]. Qed.
Lemma charList_read:forall phi cs,forallb(resolved env)B.litGuardNames=true->
  interp_charList cval' env' phi cs=interp_charList cval env phi cs.
Proof.
  intros phi cs hg;assert(hname:forall c,In c B.litGuardNames->resolved env c=true)by(intros c hc;eapply forallb_forall;eauto).
  assert(hnil:resolved env listNilName=true)by(apply hname;unfold B.litGuardNames;simpl;tauto).
  assert(hcons:resolved env listConsName=true)by(apply hname;unfold B.litGuardNames;simpl;tauto).
  assert(hchar:resolved env charName=true)by(apply hname;unfold B.litGuardNames;simpl;tauto).
  assert(hcn:resolved env charOfNatName=true)by(apply hname;unfold B.litGuardNames;simpl;tauto).
  assert(hzero:resolved env natZeroName=true)by(apply hname;unfold B.litGuardNames;simpl;tauto).
  assert(hsucc:resolved env natSuccName=true)by(apply hname;unfold B.litGuardNames;simpl;tauto).
  induction cs;cbn[interp_charList].
  - rewrite(literalParams_eq listNilName hnil),(values listNilName hnil),(values charName hchar);reflexivity.
  - rewrite(literalParams_eq listConsName hcons),(values listConsName hcons),(values charName hchar),(values charOfNatName hcn),
      (natLit_read phi a hzero hsucc),IHcs;reflexivity.
Qed.
Lemma strLit_read:forall phi s,forallb(resolved env)B.litGuardNames=true->
  interp_strLit cval' env' phi s=interp_strLit cval env phi s.
Proof.
  intros phi s hg;assert(hstr:resolved env stringOfListName=true)by(eapply forallb_forall;[exact hg|unfold B.litGuardNames;simpl;tauto]).
  unfold interp_strLit;rewrite(values stringOfListName hstr),(charList_read phi s hg);reflexivity.
Qed.
Theorem interp_resolved:forall e,constsResolve env e=true->forall phi rho,
  interp cval' env' phi rho e=interp cval env phi rho e.
Proof.
  induction e;intros he phi rho;cbn[constsResolve]in he;cbn[interp];try reflexivity.
  - destruct(resolved_find env n he)as[ci hc];rewrite hc,(lookup n ci hc);apply values;exact he.
  - apply andb_true_iff in he as[h1 h2];rewrite(IHe1 h1 phi rho),(IHe2 h2 phi rho);reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(IHe1 h1 phi rho);apply lamV_congr;intros x hx;apply IHe2;exact h2.
  - apply andb_true_iff in he as[h1 h2];rewrite(IHe1 h1 phi rho);apply piV_congr;intros x hx;apply IHe2;exact h2.
  - apply andb_true_iff in he as[h12 h3];apply andb_true_iff in h12 as[h1 h2];rewrite(IHe2 h2 phi rho);apply IHe3;exact h3.
  - destruct l;[apply natLit_read|apply strLit_read;exact he].
    + cbn[forallb]in he;repeat rewrite andb_true_iff in he;tauto.
    + cbn[forallb]in he;repeat rewrite andb_true_iff in he;tauto.
  - apply andb_true_iff in he as[hn he];rewrite(IHe he phi rho);reflexivity.
Qed.
End Reading.
Section Fresh.
Context{V:Type}{ST:SetTheory V}.
Theorem fresh_reading:forall cval env ci value,Env_find env(ci_name ci)=None ->forall e,
  constsResolve env e=true ->forall phi rho,
  interp(extend_cval cval(ci_name ci)value)(mkEnv(ci::env_consts env)(env_tables env))phi rho e=interp cval env phi rho e.
Proof.
  intros cval env ci value hf e he phi rho;apply(interp_resolved cval _ env _);[| |exact he].
  - intros c old hc;exact(proj2(Env_find_prepend_other hf hc)).
  - intros c hc psi;destruct(resolved_find env c hc)as[old hfind];exact(extend_cval_other cval value psi hf hfind).
Qed.
End Fresh.
End ResolvedReading.
Print Assumptions ResolvedReading.fresh_reading.
