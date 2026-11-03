(** Source-style open judgments interpreted through closed bound-variable
    syntax. EFVar itself is never sent to the legacy interpreter. The
    lemmas translate source opening, application, abstraction and beta into
    actual existing Kernel judgments, with their scoping premises explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall BlockPositivity OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module OpenTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts.
Definition readAt d e := closeN d 0 e.
Definition OpenInfer env gamma d e t := Infer env gamma (readAt d e) (readAt d t).
Definition OpenRed env gamma d e t := Red env gamma (readAt d e) (readAt d t).
Definition OpenDefEq env gamma d e t := DefEq env gamma (readAt d e) (readAt d t).
Theorem infer_fvar : forall env gamma d i ty,
  i < d -> fvarRange ty <= i -> bvarBound ty = 0 ->
  nth_error gamma (d-1-i) = Some (readAt i ty) ->
  OpenInfer env gamma d (EFVar i ty) ty.
Proof.
  intros env gamma d i ty hi hf hb hlookup.
  assert (ht : readAt d ty = liftN (S (d-1-i)) 0 (readAt i ty)).
  { unfold readAt. replace d with (i + S (d-1-i)) at 1 by lia.
    apply closeN_add; lia. }
  unfold OpenInfer; rewrite ht. unfold readAt at 1; simpl.
  apply Infer_bvar; exact hlookup.
Qed.
Theorem infer_sort : forall env gamma d u,
  OpenInfer env gamma d (ESort u) (ESort (LSucc u)).
Proof. intros; apply Infer_sort. Qed.
Theorem infer_const : forall env gamma d c us ci,
  Env_find env c = Some ci ->
  length us = length (cv_lparams (toConstantVal ci)) ->
  allLevelParamsDefined (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)) = true ->
  hasFvar (cv_type (toConstantVal ci)) = false ->
  OpenInfer env gamma d (EConst c us)
    (instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))).
Proof.
  intros env gamma d c us ci hfind hlen hlevels hclosed.
  unfold OpenInfer,readAt; simpl.
  rewrite instantiateLevels_defined by (assumption || symmetry; assumption).
  rewrite closeN_of_no_fvar by (rewrite hasFvar_instL; exact hclosed).
  eapply Infer_const; eauto.
Qed.
Theorem infer_app : forall env gamma d f a tf dom body ta,
  OpenInfer env gamma d f tf -> OpenRed env gamma d tf (EForall dom body) ->
  OpenInfer env gamma d a ta -> OpenDefEq env gamma d ta dom ->
  fvarRange body <= d -> bvarBound body <= 1 -> bvarBound a = 0 ->
  OpenInfer env gamma d (EApp f a) (instantiate1 body a 0).
Proof.
  intros env gamma d f a tf dom body ta hf hr ha he hfv hbb hab.
  unfold OpenInfer,OpenRed,OpenDefEq,readAt in *; simpl in *.
  rewrite (closeN_instantiate1 body a d 0 hfv hbb hab).
  eapply Infer_app; eauto.
Qed.
Theorem infer_pi : forall env gamma d dom body s t u v,
  fvarRange body <= d -> bvarBound body <= 1 ->
  OpenInfer env gamma d dom s -> OpenRed env gamma d s (ESort u) ->
  OpenInfer env (readAt d dom :: gamma) (S d) (instantiate1 body (EFVar d dom) 0) t ->
  OpenRed env (readAt d dom :: gamma) (S d) t (ESort v) ->
  OpenInfer env gamma d (EForall dom body) (ESort (LIMax u v)).
Proof.
  intros env gamma d dom body s t u v hfv hbb hd hs hb ht.
  unfold OpenInfer,OpenRed,readAt in *; simpl in *.
  rewrite (closeN_open_binder body d dom 0 hfv hbb) in hb.
  eapply Infer_pi; eauto.
Qed.
Theorem infer_lam : forall env gamma d dom body s bt u,
  fvarRange body <= d -> bvarBound body <= 1 -> fvarRange bt <= S d ->
  OpenInfer env gamma d dom s -> OpenRed env gamma d s (ESort u) ->
  OpenInfer env (readAt d dom :: gamma) (S d) (instantiate1 body (EFVar d dom) 0) bt ->
  OpenInfer env gamma d (ELam dom body) (EForall dom (abstract1 bt d 0)).
Proof.
  intros env gamma d dom body s bt u hfv hbb hbt hd hs hb.
  unfold OpenInfer,OpenRed,readAt in *; simpl in *.
  rewrite (closeN_open_binder body d dom 0 hfv hbb) in hb.
  rewrite (closeN_abstract1 bt d 0 hbt).
  eapply Infer_lam; eauto.
Qed.
Theorem red_beta : forall env gamma d dom body a,
  fvarRange body <= d -> bvarBound body <= 1 -> bvarBound a = 0 ->
  OpenRed env gamma d (EApp (ELam dom body) a) (instantiate1 body a 0).
Proof.
  intros env gamma d dom body a hf hb ha; unfold OpenRed,readAt; simpl.
  rewrite (closeN_instantiate1 body a d 0 hf hb ha); apply Red_beta.
Qed.
Theorem red_zeta : forall env gamma d dom body a,
  fvarRange body <= d -> bvarBound body <= 1 -> bvarBound a = 0 ->
  OpenRed env gamma d (ELet dom a body) (instantiate1 body a 0).
Proof.
  intros env gamma d dom body a hf hb ha; unfold OpenRed,readAt; simpl.
  rewrite (closeN_instantiate1 body a d 0 hf hb ha); apply Red_zeta.
Qed.
Theorem infer_let : forall env gamma d dom a body s ta result u,
  fvarRange body <= d -> bvarBound body <= 1 -> bvarBound a = 0 ->
  OpenInfer env gamma d dom s -> OpenRed env gamma d s (ESort u) ->
  OpenInfer env gamma d a ta -> OpenDefEq env gamma d ta dom ->
  OpenInfer env gamma d (instantiate1 body a 0) result ->
  OpenInfer env gamma d (ELet dom a body) result.
Proof.
  intros env gamma d dom a body s ta result u hf hb ha hd hs hv he hi.
  unfold OpenInfer,OpenRed,OpenDefEq,readAt in *; simpl in *.
  rewrite (closeN_instantiate1 body a d 0 hf hb ha) in hi.
  eapply Infer_letE; eauto.
Qed.
Section Interpretation.
Context {V : Type} `{ST : SetTheory V}.
Definition interpOpen cval env phi rho d e := @interp V ST cval env phi rho (readAt d e).
Lemma interpOpen_fvar : forall cval env phi rho d i ty,
  interpOpen cval env phi rho d (EFVar i ty) = rho (d-1-i).
Proof. reflexivity. Qed.
Lemma interpOpen_pi : forall cval env phi rho d dom body,
  fvarRange body <= d -> bvarBound body <= 1 ->
  interpOpen cval env phi rho d (EForall dom body) =
    piV (interpOpen cval env phi rho d dom)
      (fun x => interpOpen cval env phi (push x rho) (S d) (instantiate1 body (EFVar d dom) 0)).
Proof.
  intros cval env phi rho d dom body hf hb.
  unfold interpOpen,readAt; rewrite (closeN_open_binder body d dom 0 hf hb); reflexivity.
Qed.
Lemma interpOpen_lam : forall cval env phi rho d dom body,
  fvarRange body <= d -> bvarBound body <= 1 ->
  interpOpen cval env phi rho d (ELam dom body) =
    lamV (interpOpen cval env phi rho d dom)
      (fun x => interpOpen cval env phi (push x rho) (S d) (instantiate1 body (EFVar d dom) 0)).
Proof.
  intros cval env phi rho d dom body hf hb.
  unfold interpOpen,readAt; rewrite (closeN_open_binder body d dom 0 hf hb); reflexivity.
Qed.
End Interpretation.
End OpenTyping.
Print Assumptions OpenTyping.infer_fvar.
Print Assumptions OpenTyping.infer_const.
Print Assumptions OpenTyping.infer_app.
Print Assumptions OpenTyping.infer_pi.
Print Assumptions OpenTyping.infer_lam.
