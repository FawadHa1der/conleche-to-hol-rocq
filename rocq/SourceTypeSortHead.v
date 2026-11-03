(** The source type-sort reader at constant/free-variable application heads.
    Installed types, universe substitution and graded spines supply the sort. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity
  MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceSpines
  SourceIotaCertificates SourceTypeFormer PropRead PropReadInstantiation PropReadOpening PropReadLevels LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypeSortHead.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Head.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some(CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Lemma fvar_facts : forall d gamma rho i ty,
  SourceIotaCertificates.Good env m phi d gamma rho (EFVar i ty) -> Sat cv env phi gamma rho ->
  SourceIotaCertificates.Good env m phi d gamma rho ty /\
  GradedTy cv env phi rho (readAt d ty) /\
  interp cv env phi rho (readAt d (EFVar i ty)) ∈ˢ interp cv env phi rho (readAt d ty).
Proof.
  intros d gamma rho i ty [hf [hc hg]] hs.
  destruct (frame_fvar_type d i ty hf) as [hft hsub].
  destruct (leaf_member cv env phi d gamma (EFVar i ty) i ty rho hc hg hs (or_introl eq_refl)) as [ht hm].
  split; [split; [exact hft|split]|split; [exact ht|exact hm]].
  - exact (ctx_sub cv env phi d gamma _ _ hsub hc).
  - exact (leaves_gr_sub cv env phi d _ _ rho hsub hg).
Qed.
Theorem head : forall T d gamma rho pw,
  (forall A B, T<>EForall A B) -> (forall u, T<>ESort u) ->
  SourceIotaCertificates.Good env m phi d gamma rho T -> Sat cv env phi gamma rho ->
  GradedTy cv env phi rho (readAt d T) -> PropRead.typeSortPW env T=Some pw ->
  UniverseCompare.holds phi pw=true -> interp cv env phi rho (readAt d T) ∈ˢ typeU 0.
Proof.
  intros T d gamma rho pw hpi hsort hg hs [hw ht] hp hholds.
  unfold PropRead.typeSortPW in hp; rewrite (PropReadOpening.go_head env T T 0 hpi hsort),PropReadInstantiation.args_length in hp.
  assert (hgood : SourceIotaCertificates.Good env m phi d gamma rho
    (mkAppN (getAppFn T) (getAppArgs T))) by (rewrite mkAppN_getApp; exact hg).
  apply SourceSpines.good in hgood as [hhead hargs].
  assert (hread : readAt d T=mkAppN (readAt d (getAppFn T)) (map (readAt d) (getAppArgs T))).
  { rewrite <-SourceSpines.reading,mkAppN_getApp; reflexivity. }
  rewrite hread in hw,ht |- *.
  destruct (getAppFn T) as [i|i ty|u|c us|f a|A b|A B|A a b|lit|sn idx sub] eqn:hfn;
    cbn [PropRead.headTypePW] in hp; try discriminate.
  - destruct (PropReadInstantiation.residual_inv _ _ hp) as [u [hu ->]].
    destruct (fvar_facts d gamma rho i ty hhead hs) as [hgt [hwt hmt]].
    pose proof (SourceTypeFormer.application env m phi definition_scope d gamma rho hs
      (getAppArgs T) ty (readAt d (EFVar i ty)) u hgt hwt hmt hargs hw (IsTy_ne_pt ht) hu) as hm.
    rewrite UniverseCompare.zeronessOf_holds in hholds; apply Nat.eqb_eq in hholds; rewrite hholds in hm; exact hm.
  - destruct (Env_find env c) as [ci|] eqn:hfind; [|discriminate].
    destruct (length us =? length(cv_lparams(toConstantVal ci))) eqn:hlen; [|discriminate].
    apply Nat.eqb_eq in hlen.
    destruct (PropRead.residualPW (PropRead.peelPisW env (length(getAppArgs T)) (cv_type(toConstantVal ci)))) as [pw0|] eqn:hres; [|discriminate].
    inversion hp; subst pw.
    destruct (PropReadInstantiation.residual_inv _ _ hres) as [u [hu ->]].
    destruct hhead as [hfh [hch hgh]].
    pose proof (SourceConstants.infer env m phi d c us ci hfind hlen (declaration_scope c ci hfind) hfh) as hfull.
    destruct hfull as [hft [hsub hsem]].
    destruct (hsem gamma rho hch hs hgh) as [_ [hgt hmem]].
    assert (hgoodt : SourceIotaCertificates.Good env m phi d gamma rho
      (instantiateLevels (cv_lparams(toConstantVal ci)) us (cv_type(toConstantVal ci)))).
    { split; [exact hft|split].
      - exact (ctx_sub cv env phi d gamma _ _ hsub hch).
      - exact (leaves_gr_sub cv env phi d _ _ rho hsub hgh). }
    pose proof (PropReadLevels.peeled_sort env (length(getAppArgs T)) (cv_type(toConstantVal ci))
      (cv_lparams(toConstantVal ci)) us u hu) as hpeel.
    pose proof (SourceTypeFormer.application env m phi definition_scope d gamma rho hs
      (getAppArgs T) _ (readAt d (EConst c us)) _ hgoodt hgt hmem hargs hw (IsTy_ne_pt ht) hpeel) as hm.
    pose proof (PropReadLevels.zero_after_substitution phi (cv_lparams(toConstantVal ci)) us u hholds) as hz.
    rewrite hz in hm; exact hm.
Qed.
End Head.
End SourceTypeSortHead.
Print Assumptions SourceTypeSortHead.head.
