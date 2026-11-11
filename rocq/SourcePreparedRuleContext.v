(** Major preparation transports source frames and leaf contexts even
    when the major denotes the proof point. It supplies Good prepared
    arguments, never silently WellDenoted arguments; case-three's actual
    certificates provide that additional fact where needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenTyping
  SourceFrame SourceContext SourceClaims SourceSpines SourceConstants SourceIotaCertificates
  SourceComparisonValues NonpointRuleSource.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreparedRuleContext.
Import BlockInstallation OpenTyping SourceFrame SourceContext.
Lemma argument_frame:forall e d a,Frame d e->In a(getAppArgs e)->Frame d a.
Proof.
  intros e d a hf ha;rewrite <-(mkAppN_getApp e)in hf;apply SourceSpines.frame in hf as[_ hs].
  exact(proj1(Forall_forall _ _)hs a ha).
Qed.
Lemma argument_leaves:forall e a,In a(getAppArgs e)->LeavesSub a e.
Proof. intros e a ha;rewrite <-(mkAppN_getApp e);exact(SourceSpines.arg_sub _ _ a ha). Qed.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(d:nat).
Local Abbreviation cval:=(em_cval model).
Theorem good:forall major prepared,SourceClaims.Red env model phi d major prepared->
  forall gamma rho,SourceIotaCertificates.Good env model phi d gamma rho major->
  SourceIotaCertificates.Good env model phi d gamma rho prepared.
Proof.
  intros major prepared red gamma rho[hf[hc hg]].
  destruct(red hf)as[hp[hs rest]];split;[exact hp|split].
  - exact(ctx_sub cval env phi d gamma major prepared hs hc).
  - exact(leaves_gr_sub cval env phi d major prepared rho hs hg).
Qed.
Theorem arguments:forall e mi prepared,
  length(getAppArgs e)=mi+1->SourceClaims.Red env model phi d(nth mi(getAppArgs e)(EBVar 0))prepared->
  forall gamma rho,SourceComparisonValues.Ready env model phi d gamma rho e->
  Forall(SourceComparisonValues.Ready env model phi d gamma rho)(getAppArgs e) /\
  SourceIotaCertificates.Good env model phi d gamma rho prepared /\
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)(getAppArgs prepared).
Proof.
  intros e mi prepared hlen red gamma rho ready.
  pose proof(SourceComparisonValues.args env model phi d gamma rho e ready)as hargs.
  assert(hmajor:In(nth mi(getAppArgs e)(EBVar 0))(getAppArgs e))by(apply nth_In;lia).
  pose proof(proj1(proj1(Forall_forall _ _)hargs _ hmajor))as hg.
  pose proof(good _ _ red gamma rho hg)as hp;split;[exact hargs|split;[exact hp|]].
  rewrite <-(mkAppN_getApp prepared)in hp;exact(proj2(proj1(SourceSpines.good env model phi d gamma rho _ _)hp)).
Qed.
Theorem reduct_frame:forall e mi prepared rhs rp cp,
  length(getAppArgs e)=mi+1->SourceClaims.Red env model phi d(nth mi(getAppArgs e)(EBVar 0))prepared->
  hasFvar rhs=false->BlockPositivity.bvarBound rhs=0->Frame d e->
  let output:=mkAppN rhs(firstn rp(getAppArgs e)++skipn cp(getAppArgs prepared))in
  Frame d output /\LeavesSub output e.
Proof.
  intros e mi prepared rhs rp cp hlen red hclosed hbound hf output.
  assert(hmajor:In(nth mi(getAppArgs e)(EBVar 0))(getAppArgs e))by(apply nth_In;lia).
  destruct(red(argument_frame e d _ hf hmajor))as[hp[hs rest]].
  assert(hargs:Forall(Frame d)(getAppArgs e)).
  { apply Forall_forall;intros a ha;exact(argument_frame e d a hf ha). }
  assert(hprepared:Forall(Frame d)(getAppArgs prepared)).
  { apply Forall_forall;intros a ha;exact(argument_frame prepared d a hp ha). }
  split.
  - apply SourceSpines.frame;split;[apply SourceConstants.closed_frame;assumption|].
    exact(NonpointRuleSource.selected_forall Expr(Frame d)(getAppArgs e)(getAppArgs prepared)rp cp hargs hprepared).
  - intros leaf hl;apply SourceSpines.leaves in hl;destruct hl as[hh|[a[ha hleaf]]].
    + rewrite(SourceConstants.closed_leaves rhs hclosed)in hh;contradiction.
    + destruct(NonpointRuleSource.selected_in Expr(getAppArgs e)(getAppArgs prepared)rp cp a ha)as[hin|hin].
      * exact(argument_leaves e a hin leaf hleaf).
      * apply(argument_leaves e _ hmajor);apply hs;exact(argument_leaves prepared a hin leaf hleaf).
Qed.
End Contexts.
End SourcePreparedRuleContext.
Print Assumptions SourcePreparedRuleContext.arguments.
Print Assumptions SourcePreparedRuleContext.reduct_frame.
