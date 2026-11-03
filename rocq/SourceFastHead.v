(** A positive head-proof reader answer is the proof point. Universe support
    is proved for the stored syntax; no support law for arbitrary values is
    assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity MajorPreparation
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceConstants SourceIotaCertificates
  SourceTypeSortHead SourceTypeSort SourceLevelSupport PropRead PropReadLevels LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFastHead.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Heads.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some(CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Theorem head : forall e d gamma rho pw,
  SourceIotaCertificates.Good env m phi d gamma rho e -> Sat cv env phi gamma rho ->
  PropRead.headProofPW env e=Some pw -> PropRead.isProp pw=true ->
  interp cv env phi rho (readAt d e)=pt.
Proof.
  intros e d gamma rho pw hg hs hp hprop.
  pose proof(PropRead.positive_datum_always_zero pw hprop phi) as hholds.
  destruct e; cbn [PropRead.headProofPW] in hp; try discriminate.
  - destruct(SourceTypeSortHead.fvar_facts env m phi d gamma rho n e hg hs) as [hgt [ht hm]].
    exact(eq_pt_of_mem_univ_zero (SourceTypeSort.positive env m phi declaration_scope definition_scope
      e d gamma rho pw hgt hs ht hp hholds) hm).
  - inversion hp; subst pw; discriminate.
  - destruct(Env_find env n) as [ci|] eqn:hfind; [|discriminate].
    destruct(length l =? length(cv_lparams(toConstantVal ci))) eqn:hlen; [|discriminate]; apply Nat.eqb_eq in hlen.
    destruct(PropRead.typeSortPW env (cv_type(toConstantVal ci))) as [pw0|] eqn:hread; [|discriminate].
    inversion hp; subst pw; rewrite PropReadLevels.substituted_holds in hholds.
    pose proof(declaration_scope n ci hfind) as hscope.
    destruct hscope as [hd [hclosed hbound]].
    set(psi:=UniverseCompare.substFn phi (cv_lparams(toConstantVal ci)) l).
    assert(hgraw : SourceIotaCertificates.Good env m psi 0 [] rho (cv_type(toConstantVal ci))).
    { split; [apply SourceConstants.closed_frame; assumption|].
      pose proof(ctx_nil_leaves cv env psi 0 [] (cv_type(toConstantVal ci)) eq_refl
        (SourceConstants.closed_leaves _ hclosed)) as hc.
      exact(conj(proj1 hc)(proj2 hc rho I)). }
    pose proof(SourceLevelSupport.raw_type env m n ci hfind (declaration_scope n ci hfind) psi rho) as ht.
    assert(hrawread:readAt 0 (cv_type(toConstantVal ci))=cv_type(toConstantVal ci)).
    { unfold readAt; apply closeN_of_no_fvar; exact hclosed. }
    assert(hpropTy:interp cv env psi rho (cv_type(toConstantVal ci)) ∈ˢ typeU 0).
    { rewrite <-hrawread; apply(SourceTypeSort.positive env m psi declaration_scope definition_scope
        _ 0 [] rho pw0 hgraw I); [rewrite hrawread; exact ht|exact hread|exact hholds]. }
    pose proof(SourceLevelSupport.reading env m (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))
      psi (Level_substFn phi (cv_lparams(toConstantVal ci)) l) rho hd
      (SourceLevelSupport.substitutions_agree _ _ phi (eq_sym hlen))) as he.
    fold cv in he; rewrite he in hpropTy.
    destruct(@Env_find_In env n ci hfind) as [hin hname].
    destruct(@em_mem V ST env m ci hin (Level_substFn phi (cv_lparams(toConstantVal ci)) l) rho) as [_ hm].
    rewrite hname in hm.
    change (interp cv env phi rho (EConst n l)=pt); cbn [interp]; rewrite hfind.
    exact(eq_pt_of_mem_univ_zero hpropTy hm).
  - inversion hp; subst pw; discriminate.
  - inversion hp; subst pw; discriminate.
  - destruct(Env_findTable env n); [|discriminate].
    destruct(n0 <? pt_numFields p); [|discriminate].
    destruct(PropRead.typeSortPW env (pe_body(ProjTable_entry p n0))) as [p0|]; [|discriminate].
    destruct p0; [inversion hp; subst pw; discriminate|discriminate].
Qed.
End Heads.
End SourceFastHead.
Print Assumptions SourceFastHead.head.
