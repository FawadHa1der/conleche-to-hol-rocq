(** The generated recursor constant validator supplies ordinary closed
    type semantics from the source inference/sort services. This uses its
    actual ConstantChecked witness, including its freshness and scopes. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockRecursorFacts
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  SourceClaims SourceConstants SourceFull.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedDeclarationTyping.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Lemma scope:forall ops env cv,BlockRecursorFacts.ConstantChecked ops env cv->
  SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv).
Proof.
  intros ops env cv h;destruct h as[_[_[_[hb[hf[hl rest]]]]]].
  apply bounded_spec in hb;unfold SourceConstants.ClosedWithParams;repeat split;auto;lia.
Qed.
Section Typing.
Context{V:Type}`{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps).
Hypothesis infer:forall phi e ty,opInfer ops env 0 e=ret ty->SourceClaims.Full env model phi 0 e ty.
Hypothesis sort:forall phi ty u,opEnsureSort ops env 0 ty=ret u->SourceClaims.Red env model phi 0 ty(ESort u).
Theorem universe:forall cv,BlockRecursorFacts.ConstantChecked ops env cv->exists u,forall phi rho,
  WellDenoted(em_cval model)env phi rho(cv_type cv) /\
  interp(em_cval model)env phi rho(cv_type cv) ∈ˢ typeU(Level_eval phi u).
Proof.
  intros cv hc;destruct(scope ops env cv hc)as[hl[hf hb]].
  destruct hc as[_[_[_[_[_[_[_[ty[u[hi hs]]]]]]]]]].
  exists u;intros phi rho;pose proof(SourceConstants.closed_frame 0(cv_type cv)hf hb)as hframe.
  pose proof(ctx_nil_leaves(em_cval model)env phi 0[](cv_type cv)eq_refl(SourceConstants.closed_leaves(cv_type cv)hf))as[hctx hleaves].
  assert(hsat:Sat(em_cval model)env phi[]rho)by exact I.
  pose proof(SourceFull.type_in_sort env model phi 0(cv_type cv)ty u[]rho
    (infer phi _ _ hi)(sort phi _ _ hs)hframe hctx hsat(hleaves rho hsat))as hr.
  unfold readAt in hr;rewrite closeN_of_no_fvar in hr by exact hf;exact hr.
Qed.
Theorem type_sound:forall cv,BlockRecursorFacts.ConstantChecked ops env cv->forall phi rho,
  WellDenoted(em_cval model)env phi rho(cv_type cv) /\ IsTy(interp(em_cval model)env phi rho(cv_type cv)).
Proof.
  intros cv hc phi rho;destruct(universe cv hc)as[u hu];destruct(hu phi rho)as[hw ht];split;[exact hw|exact(IsTy_of_mem_typeU ht)].
Qed.
End Typing.
End GeneratedDeclarationTyping.
Print Assumptions GeneratedDeclarationTyping.type_sound.
