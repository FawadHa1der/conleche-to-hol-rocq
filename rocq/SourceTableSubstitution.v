(** The projection-table compiler uses capture-avoiding substitution on
    open de Bruijn expressions. Its raw operations agree with the semantic
    substitution operations on the closed source annotations admitted by
    the actual table guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockTail HoleMono ParameterReading.
Unset Implicit Arguments.
Module SourceTableSubstitution.
Import UniformBlockInstall.
Lemma lift_free:forall e amount cutoff,hasFvar(liftLoose amount cutoff e)=hasFvar e.
Proof.
  induction e;intros;cbn[liftLoose hasFvar];try reflexivity;
    try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;try reflexivity.
  destruct(cutoff<=?n);reflexivity.
Qed.
Lemma lift:forall e,hasFvar e=false->forall amount cutoff,liftLoose amount cutoff e=liftN amount cutoff e.
Proof.
  induction e;intros hf amount cutoff;cbn[hasFvar]in hf;try discriminate;
    cbn[liftLoose liftN];try reflexivity.
  - destruct(cutoff<=?n)eqn:hl;destruct(n<?cutoff)eqn:hr;try reflexivity;
      first[apply Nat.leb_le in hl|apply Nat.leb_gt in hl];
      first[apply Nat.ltb_lt in hr|apply Nat.ltb_ge in hr];lia.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 h1),(IHe2 h2);reflexivity.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 h1),(IHe2 h2);reflexivity.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 h1),(IHe2 h2);reflexivity.
  - apply orb_false_iff in hf as[h12 h3];apply orb_false_iff in h12 as[h1 h2];rewrite(IHe1 h1),(IHe2 h2),(IHe3 h3);reflexivity.
  - rewrite(IHe hf);reflexivity.
Qed.
Lemma substitute_free:forall e v d,hasFvar e=false->hasFvar v=false->hasFvar(instantiate1Lift e v d)=false.
Proof.
  induction e;intros v d hf hv;cbn[hasFvar]in hf;try discriminate;
    cbn[instantiate1Lift hasFvar];try reflexivity.
  - destruct(n=?d);[rewrite lift_free;exact hv|destruct(d<?n);reflexivity].
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 v d h1 hv),(IHe2 v d h2 hv);reflexivity.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 v d h1 hv),(IHe2 v(S d)h2 hv);reflexivity.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 v d h1 hv),(IHe2 v(S d)h2 hv);reflexivity.
  - apply orb_false_iff in hf as[h12 h3];apply orb_false_iff in h12 as[h1 h2];
      rewrite(IHe1 v d h1 hv),(IHe2 v d h2 hv),(IHe3 v(S d)h3 hv);reflexivity.
  - exact(IHe v d hf hv).
Qed.
Theorem substitute:forall e v d,hasFvar e=false->hasFvar v=false->instantiate1Lift e v d=inst e v d.
Proof.
  induction e;intros v d hf hv;cbn[hasFvar]in hf;try discriminate;
    cbn[instantiate1Lift inst];try reflexivity.
  - destruct(n=?d)eqn:he;destruct(n<?d)eqn:hl;destruct(d<?n)eqn:hr;
      try solve[rewrite(lift v hv);reflexivity];try reflexivity;
      first[apply Nat.eqb_eq in he|apply Nat.eqb_neq in he];
      first[apply Nat.ltb_lt in hl|apply Nat.ltb_ge in hl];
      first[apply Nat.ltb_lt in hr|apply Nat.ltb_ge in hr];lia.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 v d h1 hv),(IHe2 v d h2 hv);reflexivity.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 v d h1 hv),(IHe2 v(S d)h2 hv);reflexivity.
  - apply orb_false_iff in hf as[h1 h2];rewrite(IHe1 v d h1 hv),(IHe2 v(S d)h2 hv);reflexivity.
  - apply orb_false_iff in hf as[h12 h3];apply orb_false_iff in h12 as[h1 h2];
      rewrite(IHe1 v d h1 hv),(IHe2 v d h2 hv),(IHe3 v(S d)h3 hv);reflexivity.
  - rewrite(IHe v d hf hv);reflexivity.
Qed.
Section Semantics.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem reading:forall e v rho,hasFvar e=false->hasFvar v=false->
  interp cval env phi rho(instantiate1Lift e v 0)=interp cval env phi(push(interp cval env phi rho v)rho)e.
Proof. intros;rewrite substitute by assumption;apply interp_inst0. Qed.
Theorem denotation:forall e v rho,hasFvar e=false->hasFvar v=false->WellDenoted cval env phi rho v->
  (WellDenoted cval env phi rho(instantiate1Lift e v 0)<->WellDenoted cval env phi(push(interp cval env phi rho v)rho)e).
Proof. intros;rewrite substitute by assumption;apply WellDenoted_inst0;assumption. Qed.
Theorem reading_under:forall e v prior rho,hasFvar e=false->hasFvar v=false->
  interp cval env phi(HoleMonotonicity.consList prior rho)(instantiate1Lift e v(length prior))=
  interp cval env phi(HoleMonotonicity.consList prior(push(interp cval env phi rho v)rho))e.
Proof.
  intros e v prior rho hf hv;rewrite substitute by assumption;rewrite interp_inst.
  rewrite(interp_ext cval env phi v(ParameterTelescopeReading.shiftE_consList prior rho)).
  apply interp_ext;apply ParameterTelescopeReading.instE_consList.
Qed.
Theorem denotation_under:forall e v prior rho,hasFvar e=false->hasFvar v=false->WellDenoted cval env phi rho v->
  (WellDenoted cval env phi(HoleMonotonicity.consList prior rho)(instantiate1Lift e v(length prior))<->
   WellDenoted cval env phi(HoleMonotonicity.consList prior(push(interp cval env phi rho v)rho))e).
Proof.
  intros e v prior rho hf hv hw;rewrite substitute by assumption.
  assert(hwv:WellDenoted cval env phi(shiftE(length prior)0(HoleMonotonicity.consList prior rho))v).
  { apply(proj2(WellDenoted_ext cval env phi v(ParameterTelescopeReading.shiftE_consList prior rho)));exact hw. }
  rewrite(WellDenoted_inst cval env phi e v(length prior)_ hwv).
  rewrite(interp_ext cval env phi v(ParameterTelescopeReading.shiftE_consList prior rho)).
  apply WellDenoted_ext;apply ParameterTelescopeReading.instE_consList.
Qed.
End Semantics.
End SourceTableSubstitution.
Print Assumptions SourceTableSubstitution.denotation.
