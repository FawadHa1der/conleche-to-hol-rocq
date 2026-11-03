(** Actual quick equality and constant-headed spine comparison, with the
    recursive semantic hypotheses exposed for the core's mutual induction. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax SyntaxEquality Denotes Semantics
  LevelCompare BlockInstall CoreLiterals IotaExecution CoreReduction CoreCertificates CoreDefEq
  SourceClaims SourceDefEq SourceLambda.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuick.
Import BlockInstallation CoreLiterals.
Section Quick.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (r : CoreReduction.Calls).
Hypothesis defeq_calls : forall d a b, CoreReduction.defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis infer_calls : forall d a T, CoreReduction.infer r env d a=ret T -> SourceClaims.Full env m phi d a T.
Local Opaque CoreDefEq.lamsFuel.
Theorem quick : forall mode d a b,
  verifiedChecks mode=true -> CoreDefEq.quickDefEq mode r env d a b=ret (Some true) ->
  SourceClaims.DefEq env m phi d a b.
Proof.
  intros mode d a b hm h; unfold CoreDefEq.quickDefEq in h.
  destruct (eqExpr a b) eqn:he.
  { apply eqExpr_true in he; subst; apply SourceDefEq.refl. }
  destruct a as [i|i ty|u|c us|f a|A body|A B|A v body|lit|sn idx e];
    destruct b as [i'|i' ty'|u'|c' us'|f' a'|A' body'|A' B'|A' v' body'|lit'|sn' idx' e']; try discriminate.
  - apply bind_ok in h as [ok [hc h]]; inversion h; subst ok.
    apply SourceDefEq.sort; unfold liftFueled in hc.
    destruct (UniverseCompare.isEquiv u u') as [[|]|] eqn:hu; try discriminate; reflexivity.
  - apply bind_ok in h as [ok [hc h]]; inversion h; subst ok.
    apply SourceLambda.equal_defeq; eapply SourceLambda.telescope; eauto.
  - apply bind_ok in h as [ok [hc h]]; destruct ok; try discriminate.
    apply bind_ok in h as [ok [hb h]]; inversion h; subst ok.
    apply SourceDefEq.pi; apply defeq_calls; assumption.
  - destruct (literal_eq_dec lit lit'); [subst; apply SourceDefEq.refl|discriminate].
Qed.
Lemma list_calls : forall d xs ys,
  CoreCertificates.defEqList r env d xs ys=ret true ->
  Forall2 (SourceClaims.DefEq env m phi d) xs ys.
Proof.
  intros d xs ys h; apply IotaExecution.defEqList_success in h.
  induction h; constructor; [apply defeq_calls; exact H|exact IHh].
Qed.
Lemma applications : forall d xs ys f g,
  Forall2 (SourceClaims.DefEq env m phi d) xs ys ->
  SourceClaims.DefEq env m phi d f g -> SourceClaims.DefEq env m phi d (mkAppN f xs) (mkAppN g ys).
Proof.
  intros d xs ys f g h; revert f g; induction h; intros f g he; cbn [mkAppN]; [exact he|].
  apply IHh; apply SourceDefEq.application; assumption.
Qed.
Lemma forall2_reverse : forall (R : Expr -> Expr -> Prop) xs ys,
  Forall2 R xs ys -> Forall2 R (rev xs) (rev ys).
Proof. intros R xs ys h; induction h; cbn; [constructor|apply Forall2_app; [exact IHh|constructor; [exact H|constructor]]]. Qed.
Theorem spine : forall d a b,
  CoreDefEq.defeqSpine r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold CoreDefEq.defeqSpine in h.
  destruct (getAppFn a) as [i|i ty|u|c us|f aa|A body|A B|A v body|lit|sn idx e] eqn:ha; try discriminate.
  destruct (getAppFn b) as [i'|i' ty'|u'|c' us'|f' aa'|A' body'|A' B'|A' v' body'|lit'|sn' idx' e'] eqn:hb; try discriminate.
  destruct (Name_eqb c c' && (length (getAppArgs a) =? length (getAppArgs b))) eqn:hc; try discriminate.
  apply andb_true_iff in hc as [hc hl]; apply Name_eqb_eq in hc; subst c'.
  destruct (UniverseCompare.isEquivList us us') as [[|]|] eqn:hu; try discriminate.
  apply list_calls in h; apply forall2_reverse in h; rewrite !rev_involutive in h.
  rewrite <- (mkAppN_getApp a),<- (mkAppN_getApp b),ha,hb.
  apply applications; [exact h|apply SourceDefEq.constant; exact hu].
Qed.
End Quick.
End SourceQuick.
Print Assumptions SourceQuick.quick.
Print Assumptions SourceQuick.spine.
