(** Exact source application-spine frames, leaves and semantic context splits. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceReduction SourceIotaCertificates.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSpines.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Lemma frame : forall args d f, Frame d (mkAppN f args) <-> Frame d f /\ Forall (Frame d) args.
Proof.
  induction args as [|a args ih]; intros d f; cbn [mkAppN].
  - split; [intro h; split; [exact h|constructor]|intros [h _]; exact h].
  - rewrite ih,SourceReduction.frame_app; split.
    + intros [[hf ha] hs]; split; [exact hf|constructor; assumption].
    + intros [hf hs]; inversion hs; subst; auto.
Qed.
Lemma leaves : forall args f l,
  In l (fvarLeaves (mkAppN f args)) <->
  In l (fvarLeaves f) \/ exists a, In a args /\ In l (fvarLeaves a).
Proof.
  induction args as [|a args ih]; intros f l; cbn [mkAppN].
  - split; [auto|intros [h|[x [h _]]]; [exact h|contradiction]].
  - rewrite ih; cbn [fvarLeaves]; rewrite in_app_iff; split.
    + intros [[h|h]|[x [hx hl]]]; [auto|right; exists a; simpl; auto|right; exists x; simpl; auto].
    + intros [h|[x [[hx|hx] hl]]]; [auto|subst; auto|right; exists x; auto].
Qed.
Lemma arg_sub : forall args f a, In a args -> LeavesSub a (mkAppN f args).
Proof. intros args f a ha l hl; apply leaves; right; exists a; auto. Qed.
Lemma head_sub : forall args f, LeavesSub f (mkAppN f args).
Proof. intros args f l hl; apply leaves; auto. Qed.
Lemma reading : forall args d f,
  readAt d (mkAppN f args)=mkAppN (readAt d f) (map (readAt d) args).
Proof. induction args; intros; cbn [mkAppN map]; [reflexivity|rewrite IHargs; reflexivity]. Qed.
Section Good.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat) (d : nat) (gamma : list Expr) (rho : nat->V).
Lemma good : forall args f,
  SourceIotaCertificates.Good env m phi d gamma rho (mkAppN f args) <->
  SourceIotaCertificates.Good env m phi d gamma rho f /\
  Forall (SourceIotaCertificates.Good env m phi d gamma rho) args.
Proof.
  induction args as [|a args ih]; intro f; cbn [mkAppN].
  - split; [intro h; split; [exact h|constructor]|intros [h _]; exact h].
  - rewrite ih,SourceIotaCertificates.good_app; split.
    + intros [[hf ha] hs]; split; [exact hf|constructor; assumption].
    + intros [hf hs]; inversion hs; subst; auto.
Qed.
End Good.
End SourceSpines.
Print Assumptions SourceSpines.good.
