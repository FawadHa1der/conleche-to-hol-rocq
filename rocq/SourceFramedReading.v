(** Normalized type readings at the actual annotated source contexts.
    This is intentionally local to satisfying valuations. Scoped syntax
    and a well-denoted erased reading alone do not discharge the source
    checker's annotation-consistency premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenTyping
  FlatPosMono HoleMono SourceFrame SourceContext SourceClaims ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFramedReading.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono SourceFrame SourceContext.
Lemma scope:forall d e,Frame d e->Scoped d e.
Proof. intros d e[hw[hb hl]];split;[exact(wscoped_range e d hw)|exact hb]. Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation FT:=(ParameterContextBridge.FramedType cv env phi).
Definition At(rho:nat->V)d e:=exists gamma,FT gamma d e /\Sat cv env phi gamma rho.
Definition On(r:HoleMonotonicity.FrameRel)d e:=Frame d e /\forall rho rho',r rho rho'->At rho d e /\At rho' d e.
Definition Both(r:HoleMonotonicity.FrameRel)A:HoleMonotonicity.FrameRel:=fun s s'=>exists x rho rho',
  s=push x rho /\s'=push x rho' /\r rho rho' /\x ∈ˢ interp cv env phi rho A /\x ∈ˢ interp cv env phi rho' A.
Theorem at_type:forall rho d e,At rho d e->TypeAt cv env phi rho d e.
Proof. intros rho d e[g[[hf[hc hs]]hg]];exact(proj2(hs rho hg)). Qed.
Theorem graded:forall r d e,On r d e->GradedOn cv env phi r d e.
Proof. intros r d e[hf hs]rho rho' hr;destruct(hs rho rho' hr)as[ha hb];split;apply at_type;assumption. Qed.
Theorem of_context:forall gamma r d e,FT gamma d e->
  (forall rho rho',r rho rho'->Sat cv env phi gamma rho /\Sat cv env phi gamma rho')->On r d e.
Proof. intros gamma r d e ht hs;split;[exact(proj1 ht)|intros rho rho' hr;destruct(hs rho rho' hr);split;exists gamma;auto]. Qed.
Theorem framed_normal:forall gamma d e nf,FT gamma d e->SourceClaims.Red env model phi d e nf->
  FT gamma d nf /\forall rho,Sat cv env phi gamma rho->interp cv env phi rho(readAt d e)=interp cv env phi rho(readAt d nf).
Proof.
  intros gamma d e nf[he[hc hsem]]hred;destruct(hred he)as[hf[hsub hr]];split.
  - split;[exact hf|split;[exact(ctx_sub cv env phi d gamma e nf hsub hc)|]].
    intros rho hs;destruct(hsem rho hs)as[hg[hw ht]];destruct(hr gamma rho hc hs hg hw(IsTy_ne_pt ht))as[hwn heq].
    split;[exact(leaves_gr_sub cv env phi d e nf rho hsub hg)|split;[exact hwn|rewrite <-heq;exact ht]].
  - intros rho hs;destruct(hsem rho hs)as[hg[hw ht]];exact(proj2(hr gamma rho hc hs hg hw(IsTy_ne_pt ht))).
Qed.
Theorem normal:forall r d e nf,On r d e->SourceClaims.Red env model phi d e nf->On r d nf.
Proof.
  intros r d e nf[hf hsem]hr;split;[exact(proj1(hr hf))|intros rho rho' hrel].
  destruct(hsem rho rho' hrel)as[[g[hg hs]][g'[hg' hs']]];split.
  - exists g;split;[exact(proj1(framed_normal g d e nf hg hr))|exact hs].
  - exists g';split;[exact(proj1(framed_normal g' d e nf hg' hr))|exact hs'].
Qed.
Theorem equal:forall rho d e nf,At rho d e->SourceClaims.Red env model phi d e nf->
  interp cv env phi rho(readAt d e)=interp cv env phi rho(readAt d nf).
Proof. intros rho d e nf[g[ht hs]]hr;exact(proj2(framed_normal g d e nf ht hr)rho hs). Qed.
Theorem domain:forall r d A B,On r d(EForall A B)->On r d A.
Proof.
  intros r d A B[hf hs];split;[exact(proj1(ParameterContextBridge.frame_pi_parts _ _ _ hf))|].
  intros rho rho' hr;destruct(hs rho rho' hr)as[[g[ht hg]][g'[ht' hg']]];split.
  - exists g;split;[exact(ParameterContextBridge.domain cv env phi g d A B ht)|exact hg].
  - exists g';split;[exact(ParameterContextBridge.domain cv env phi g' d A B ht')|exact hg'].
Qed.
Theorem at_open:forall rho d A B x,At rho d(EForall A B)->x ∈ˢ interp cv env phi rho(readAt d A)->
  At(push x rho)(S d)(instantiate1 B(EFVar d A)0).
Proof.
  intros rho d A B x[g[ht hs]]hx;exists(readAt d A::g);split.
  - exact(ParameterContextBridge.open_equal cv env phi g d A A B ht(fun _ _=>eq_refl)).
  - apply(proj2(@Sat_cons V ST cv env phi(readAt d A)g x rho));split;[exact hs|].
    pose proof(proj2(proj2(ParameterContextBridge.domain cv env phi g d A B ht))rho hs)as[hg[hw hty]].
    exact(conj hw(conj hty hx)).
Qed.
Theorem open_pi:forall r d A B,On r d(EForall A B)->On(Both r(readAt d A))(S d)(instantiate1 B(EFVar d A)0).
Proof.
  intros r d A B[hf hs];split.
  - destruct(ParameterContextBridge.frame_pi_parts d A B hf)as[hA[hw[hb hl]]];apply frame_open;assumption.
  - intros s s'[x[rho[rho'[-> [-> [hr[hx hx']]]]]]];destruct(hs rho rho' hr)as[ha hb];split;apply at_open;assumption.
Qed.
End Reading.
End SourceFramedReading.
Print Assumptions SourceFramedReading.normal.
Print Assumptions SourceFramedReading.open_pi.
