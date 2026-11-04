(** Actual WF pin guards and characteristic syntax supply every frame
    needed by the cached query simulation, including type pins and the
    depth-four proof application. No semantic checking premise is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceFrame SourceScopes SourceConstants SourceBinder SourceReduction
  NatOperationChecks NatWfChecks NatSubstitution NatWfFrames NatWfContext.
Import ListNotations.
Unset Implicit Arguments.
Module CachedWfFrames.
Import BlockInstallation SourceFrame NatOperationChecks NatWfChecks.
Lemma closed:forall d e,looseBVarsBounded 0 e=true->negb(hasFvar e)=true->Frame d e.
Proof. intros;apply negb_true_iff in H0;apply bounded_spec in H;apply SourceConstants.closed_frame;[exact H0|lia]. Qed.
Lemma stored:forall env,SourceScopes.Scoped env->forall n,Frame 0(typePinStored env n).
Proof.
  intros env hs n;unfold typePinStored;destruct(Env_find env n)as[ci|]eqn:hf.
  - destruct(SourceScopes.declaration_scope env hs n ci hf)as[_[hc hb]];apply SourceConstants.closed_frame;assumption.
  - apply SourceConstants.closed_frame;reflexivity.
Qed.
Theorem pin:forall ps env c,SourceScopes.Scoped env->divModPinGuard ps env c=true->
  Frame 0(divModDeclPin ps c)/\Forall(fun p=>Frame 0(typePinStored env(fst p))/\Frame 0(snd p))(divModTypePins ps c).
Proof.
  intros ps env c hs h;unfold divModPinGuard in h;repeat rewrite andb_true_iff in h.
  destruct h as[[[[hb hf]hl]hr]hp];split;[apply closed;assumption|].
  apply Forall_forall;intros p hin;apply forallb_forall with(x:=p)in hp;[|exact hin].
  repeat rewrite andb_true_iff in hp;destruct hp as[[[[hex hf0]hb0]hf1]hres].
  split;[apply stored;exact hs|apply closed;assumption].
Qed.
Lemma applied:forall proof hyps,Frame 4 proof->Forall(Frame 2)hyps->Frame 4(divModCertApplied proof hyps).
Proof.
  intros proof hyps hp hh.
  assert(hnat:forall d,Frame d(EConst natName[]))by(intro;apply SourceConstants.closed_frame;reflexivity).
  assert(hbase:Frame 4(EApp(EApp proof(EFVar 0(EConst natName[])))(EFVar 1(EConst natName[])))).
  { apply SourceReduction.frame_app;split;[apply SourceReduction.frame_app;split;[exact hp|]|];
      apply NatWfContext.fvar_frame;[lia|apply hnat|lia|apply hnat]. }
  destruct hyps as[|h1 rest];[exact hbase|];inversion hh as[|? ? hf1 hr];subst.
  destruct rest as[|h2 rest].
  - cbn[divModCertApplied];apply SourceReduction.frame_app;split;[exact hbase|apply NatWfContext.fvar_frame;[lia|exact hf1]].
  - destruct rest;[|exact hbase];inversion hr as[|? ? hf2 _];subst.
    cbn[divModCertApplied];apply SourceReduction.frame_app;split.
    + apply SourceReduction.frame_app;split;[exact hbase|apply NatWfContext.fvar_frame;[lia|exact hf1]].
    + apply NatWfContext.fvar_frame;[lia|apply SourceBinder.frame_weaken;exact hf2].
Qed.
Definition Inputs c value stmt:=forall env proof,divModCertGuard env c value(fst stmt)(snd stmt)proof=true->
  Frame 4(divModCertApplied(substConstAll c value proof)(map(substConst0 c value)(fst stmt))) /\
  Frame 4(substConst0 c value(snd stmt)).
Theorem statements:forall c value,Name_mem c CoreNative.natOpWfNames=true->Frame 0 value->
  Forall(Inputs c value)(divModCertStmts c).
Proof.
  intros c value hn hv;apply Forall_forall;intros[hyps eqE]hin env proof hg.
  destruct(NatWfFrames.statement c(hyps,eqE)hn hin)as[hh[[he rest]hlen]];cbn[fst snd]in *.
  unfold divModCertGuard in hg;repeat rewrite andb_true_iff in hg;destruct hg as[[[[[hb hp]hl]hr]hhg]heg].
  assert(hv2:Frame 2 value)by(apply SourceBinder.frame_weaken,SourceBinder.frame_weaken;exact hv).
  split.
  - apply applied;[apply closed;assumption|apply Forall_map].
    eapply Forall_impl;[|exact hh];intros e[hf _];apply NatSubstitution.frame;assumption.
  - apply SourceBinder.frame_weaken,SourceBinder.frame_weaken;apply NatSubstitution.frame;assumption.
Qed.
End CachedWfFrames.
Print Assumptions CachedWfFrames.pin.
Print Assumptions CachedWfFrames.statements.
