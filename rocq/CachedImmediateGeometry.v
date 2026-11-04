(** Immediate installation geometry is independent of value soundness.
    This avoids assuming semantic models for phase A before deferred
    values have been checked against their recorded prefixes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceCheckDecl SourceInductiveStage SourceDeclarationAcceptance
  SourceEnvironmentPrefix CachedState CachedDeclarationChecks CachedIndexedValues CachedBasisStage CachedQuotientStage
  CachedAxiomStage CachedReduceStage CachedNatDefinitionStage CachedImmediate.
Import ListNotations.
Unset Implicit Arguments.
Module CachedImmediateGeometry.
Import BlockInstallation CachedState CachedDeclarationChecks SourceEnvironmentPrefix.
Local Opaque CoreKnot.CoreKnot.checkFuel.
Definition Good env fe:=exists next,fe=SourceIndex.make next/\Extends env next/\(Unique env->Unique next).
Lemma same:forall env,Good env(SourceIndex.make env).
Proof. intro;exists env;split;[reflexivity|split;[apply SourceEnvironmentPrefix.reflexive|auto]]. Qed.
Lemma push:forall env ci,Env_find env(ci_name ci)=None->Good env(SourceIndex.push(SourceIndex.make env)ci).
Proof.
  intros;exists(mkEnv(ci::env_consts env)(env_tables env));split;[apply SourceIndex.push_make|split;[apply cons|intro;apply unique_cons;assumption]].
Qed.
Lemma header:forall r env cv s out,CachedIndexedValues.constant r(SourceIndex.make env)cv s=ret(tt,out)->Env_find env(cv_name cv)=None.
Proof.
  intros r env cv s out h;unfold CachedIndexedValues.constant in h;apply bind_run in h as[[][post[hh h]]].
  apply lift_run in hh as[hh he];rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh.
  exact(header_fresh env cv hh).
Qed.
Lemma basis:forall env kind s fe out,CachedBasisStage.check(SourceIndex.make env)kind s=ret(fe,out)->Good env fe.
Proof.
  intros env kind s fe out h;destruct(CachedBasisStage.success env kind s fe out h)as[ho[next[hf hc]]].
  exists next;split;[exact hf|exact(SourceEnvironmentPrefix.basis env kind next hc)].
Qed.
Lemma quotient:forall env k cv s fe out,CachedQuotientStage.check(SourceIndex.make env)k cv s=ret(fe,out)->Good env fe.
Proof.
  intros env k cv s fe out h;destruct(CachedQuotientStage.success env k cv s fe out h)as[ho[next[hf hc]]].
  destruct(SourceInductiveStage.quotient_run env k cv next hc)as[hp[[hk hb]|[hk he]]].
  - exists next;split;[exact hf|exact(SourceEnvironmentPrefix.basis env BasisQuot next hb)].
  - subst next;rewrite hf;apply same.
Qed.
Lemma native:forall r pins env cv value hint s fe out,
  CachedNatDefinitionStage.check r pins(SourceIndex.make env)cv value hint s=ret(fe,out)->Good env fe.
Proof.
  intros r pins env cv value hint s fe out h;unfold CachedNatDefinitionStage.check in h.
  apply bind_run in h as[[][post[hh h]]];pose proof(header r env cv s post hh)as hn.
  do 4(apply bind_run in h as[[][?[_ h]]]).
  inversion h;subst fe;apply push;exact hn.
Qed.
Lemma reduce:forall r env cv value s fe out,
  CachedReduceStage.check r(SourceIndex.make env)cv value s=ret(fe,out)->Good env fe.
Proof.
  intros r env cv value s fe out h;unfold CachedReduceStage.check in h.
  apply bind_run in h as[[][post[hh h]]];pose proof(header r env cv s post hh)as hn.
  do 3(apply bind_run in h as[[][?[_ h]]]).
  inversion h;subst fe;apply push;exact hn.
Qed.
Lemma axiom_tail:forall env cv next,CachedAxiomStage.pureTail env cv=ret next->
  next=env\/next=mkEnv(CIAxiom cv::env_consts env)(env_tables env).
Proof.
  intros env cv next h;unfold CachedAxiomStage.pureTail in h.
  repeat match type of h with context[if ?b then _ else _]=>destruct b end;
    try discriminate;inversion h;subst;auto.
Qed.
Lemma axiom:forall r env cv s fe out,CachedAxiomStage.check r(SourceIndex.make env)cv s=ret(fe,out)->Good env fe.
Proof.
  intros r env cv s fe out h;unfold CachedAxiomStage.check in h;destruct(Name_eqb(cv_name cv)quotSoundName).
  - destruct(CachedQuotientStage.sound_success _ cv s fe out h)as[-> ho];apply same.
  - apply bind_run in h as[[][post[hh h]]];pose proof(header r env cv s post hh)as hn.
    apply lift_run in h as[ht ho];rewrite CachedAxiomStage.tail_reference in ht.
    destruct(CachedAxiomStage.pureTail env cv)as[e|next]eqn:hc;[discriminate|];inversion ht;subst fe.
    destruct(axiom_tail env cv next hc)as[he|he];subst next;[apply same|].
    rewrite <-SourceIndex.push_make;apply push;exact hn.
Qed.
Theorem check:forall mode fuel pins installBlock env d s fe out,
  SourceDeclarationAcceptance.Supported d->CachedImmediate.check mode fuel pins installBlock(SourceIndex.make env)d s=ret(fe,out)->Good env fe.
Proof.
  intros mode fuel pins installBlock env d s fe out hd h;destruct d;cbn[CachedImmediate.check]in h.
  - eapply axiom;exact h.
  - eapply native;exact h.
  - discriminate.
  - eapply reduce;exact h.
  - eapply basis;exact h.
  - destruct hd as[k hk];unfold CachedImmediate.inductive in h;rewrite hk in h;eapply basis;exact h.
  - eapply quotient;exact h.
Qed.
Theorem step:forall mode fuel pins installBlock env d s fe out,
  SourceDeclarationAcceptance.Supported d->CachedImmediate.step mode fuel pins installBlock(SourceIndex.make env)d s=ret(fe,out)->Good env fe.
Proof. intros;rewrite CachedImmediate.flush_before_check in H0;eapply check;[exact H|exact H0]. Qed.
End CachedImmediateGeometry.
Print Assumptions CachedImmediateGeometry.check.
Print Assumptions CachedImmediateGeometry.step.
