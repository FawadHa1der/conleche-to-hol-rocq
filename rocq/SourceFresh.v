(** The fresh-name facts used by source indexed prefix views. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SetTheory Denotes Semantics EnvironmentGrowth
  BlockInstall SourceValues NatDefinitionStage SourceBasisStage SourcePins SourceInductiveStage
  SourceCheckDecl SourceBasicAcceptance.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFresh.
Import BlockInstallation.
Definition Fresh env:=NoDup(map ci_name(env_consts env)).
Theorem none_absent : forall cs n,find_const cs n=None <->~In n(map ci_name cs).
Proof.
  induction cs as[|ci cs ih];intro n;[cbn;tauto|].
  cbn[find_const map In];destruct(Name_eqb(ci_name ci)n)eqn:he.
  - apply Name_eqb_eq in he;subst n;split;[discriminate|intro h;exfalso;apply h;left;reflexivity].
  - apply Name_eqb_neq in he;rewrite ih;intuition congruence.
Qed.
Theorem cons : forall env ci,Fresh env ->Env_find env(ci_name ci)=None ->
  Fresh(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci hn hf;constructor;[apply none_absent;exact hf|exact hn].
Qed.
Theorem basis_many : forall ds env,Fresh env ->SourceBasisStage.Fresh env ds ->
  Fresh(SourceBasisStage.installed env ds).
Proof.
  induction ds as[|ci ds ih];intros env hn hf;[exact hn|].
  destruct hf as[hf ht];apply ih;[apply cons;assumption|exact ht].
Qed.
Theorem basis : forall env kind out,Fresh env ->SourceBasisStage.check env kind=ret out ->Fresh out.
Proof.
  intros env kind out hn hr;destruct(SourceBasisStage.run env kind out hr)as[_[hf ->]].
  apply basis_many;assumption.
Qed.
Theorem basic_step : forall mode ops pins env d out,Fresh env ->SourceBasicAcceptance.Basic d ->
  SourceCheckDecl.check mode ops pins env d=ret out ->Fresh out.
Proof.
  intros mode ops pins env d out hn hb hr;destruct d as[cv|cv val hint|cv val|cv val|kind|block np|k cv].
  - destruct hb as[he|he].
    + cbn[SourceCheckDecl.check]in hr;unfold SourceCheckDecl.axiom in hr;rewrite he,Name_eqb_refl in hr.
      unfold SourceInductiveStage.quotientSound in hr;destruct(SourceCanon.SourceCanon.infoEqFast _ _)in hr;
        [inversion hr;subst;exact hn|discriminate].
    + destruct(SourceCheckDecl.skipped_sorry mode ops pins env cv out he hr)as[-> hc];exact hn.
  - destruct(NatDefinitionStage.run ops pins env cv val hint out hr)as[hc[hv[-> rest]]].
    apply cons;[exact hn|exact(proj1(checkConstantVal_inv ops env cv hc))].
  - destruct(SourceCheckDecl.theorem_run mode ops pins env cv val out hr)as[hc hh].
    destruct(SourceValues.theorem_run ops env cv val out hh)as[hv[-> rest]].
    apply cons;[exact hn|exact(proj1(checkConstantVal_inv ops env cv hc))].
  - destruct(SourceCheckDecl.opaque_run mode ops pins env cv val out hr)as[hc[hh rest]].
    destruct(SourceValues.opaque_run ops env cv val out hh)as[hv ->].
    apply cons;[exact hn|exact(proj1(checkConstantVal_inv ops env cv hc))].
  - exact(basis env kind out hn hr).
  - destruct hb as[kind hk];cbn[SourceCheckDecl.check]in hr;unfold SourceInductiveStage.inductive in hr.
    rewrite hk in hr;exact(basis env kind out hn hr).
  - destruct(SourceInductiveStage.quotient_run env k cv out hr)as[_[[hk hc]|[hk ->]]];
      [exact(basis env BasisQuot out hn hc)|exact hn].
Qed.
Theorem basic_fold : forall mode ops pins ds env out,Fresh env ->Forall SourceBasicAcceptance.Basic ds ->
  SourceCheckDecl.fold mode ops pins env ds=ret out ->Fresh out.
Proof.
  intros mode ops pins ds;induction ds as[|d ds ih];intros env out hn hb hr;
    [inversion hr;subst;exact hn|].
  inversion hb as[|x xs hd hds];subst x xs;apply bind_ok in hr as[next[hs hr]].
  exact(ih next out(basic_step mode ops pins env d next hn hd hs)hds hr).
Qed.
Theorem accepted : forall mode ops pins ds env,Forall SourceBasicAcceptance.Basic ds ->
  SourceCheckDecl.checkDeclsPure mode ops pins ds=ret env ->Fresh env.
Proof. intros;apply(basic_fold mode ops pins ds Env_empty env);[constructor|assumption|assumption]. Qed.
Section Growth.
Context {V : Type} `{ST:SetTheory V}.
Theorem growth : forall env(cv:Name->(Name->nat)->V)env'(cv':Name->(Name->nat)->V),
  EnvironmentGrowth.Grows env cv env' cv' ->Fresh env ->Fresh env'.
Proof. intros env cv env' cv' hg;induction hg;intro hn;[exact hn|apply cons;auto]. Qed.
End Growth.
End SourceFresh.
Print Assumptions SourceFresh.accepted.
