(** The source's remaining head comparison: annotated variables, constants,
    application spines, guarded string expansion and verified eta. The
    structure/unit/proof fallback certificate is handled separately. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax SyntaxEquality Denotes Semantics LevelCompare
  BlockInstall CoreLiterals CoreReduction CoreCertificates CoreDefEq
  SourceClaims SourceDefEq SourceQuick SourceEta SourceLiteral.
Unset Implicit Arguments.
Module SourceStuck.
Import BlockInstallation CoreReduction CoreCertificates CoreDefEq.
Section Comparison.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (mode : CheckMode) (r : Calls).
Hypothesis verified : verifiedChecks mode=true.
Hypothesis defeq_calls : forall d a b, defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis infer_calls : forall d e T, infer r env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis io_calls : forall d e T, inferIO r env d e=ret T -> SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls : forall d e e', whnf r env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis irrel : forall d a b, stuckIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Lemma eta_left : forall d A body b,
  (ok <- etaCert mode r env d A body b;; if ok then ret true else stuckIrrel r env d (ELam A body) b)=ret true ->
  SourceClaims.DefEq env m phi d (ELam A body) b.
Proof.
  intros d A body b h; apply bind_ok in h as [ok [he h]]; destruct ok; [|apply irrel; exact h].
  eapply SourceEta.certificate; eauto.
Qed.
Lemma eta_right : forall d a A body,
  (ok <- etaCert mode r env d A body a;; if ok then ret true else stuckIrrel r env d a (ELam A body))=ret true ->
  SourceClaims.DefEq env m phi d a (ELam A body).
Proof.
  intros d a A body h; apply bind_ok in h as [ok [he h]]; destruct ok; [|apply irrel; exact h].
  apply SourceDefEq.symm; eapply SourceEta.certificate; eauto.
Qed.
Lemma applications : forall d a b,
  (eh <- defeq r env d (getAppFn a) (getAppFn b);;
    if eh then es <- defEqList r env d (getAppArgs a) (getAppArgs b);;
      if es then ret true else stuckIrrel r env d a b else stuckIrrel r env d a b)=ret true ->
  SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; apply bind_ok in h as [eh [hh h]]; destruct eh; [|apply irrel; exact h].
  apply bind_ok in h as [es [hs h]]; destruct es; [|apply irrel; exact h].
  rewrite <-(mkAppN_getApp a),<-(mkAppN_getApp b); apply SourceQuick.applications.
  - apply SourceQuick.list_calls with (r:=r); [exact defeq_calls|exact hs].
  - apply defeq_calls; exact hh.
Qed.
Lemma string_left : forall d s b c x,
  b=EApp (EConst c nil) x ->
  (if Name_eqb c stringOfListName && CoreLiterals.strLitSupported env then
    defeq r env d (strLitToConstructor s) b else stuckIrrel r env d (ELit (LitStr s)) b)=ret true ->
  SourceClaims.DefEq env m phi d (ELit (LitStr s)) b.
Proof.
  intros d s b c x he h; destruct (Name_eqb c stringOfListName && CoreLiterals.strLitSupported env) eqn:hc;
    [|apply irrel; exact h].
  apply andb_true_iff in hc as [_ hc]; apply SourceDefEq.redL with (a':=strLitToConstructor s).
  - apply SourceLiteral.str_expansion; exact hc.
  - apply defeq_calls; exact h.
Qed.
Lemma string_right : forall d s a c x,
  a=EApp (EConst c nil) x ->
  (if Name_eqb c stringOfListName && CoreLiterals.strLitSupported env then
    defeq r env d a (strLitToConstructor s) else stuckIrrel r env d a (ELit (LitStr s)))=ret true ->
  SourceClaims.DefEq env m phi d a (ELit (LitStr s)).
Proof.
  intros d s a c x he h; destruct (Name_eqb c stringOfListName && CoreLiterals.strLitSupported env) eqn:hc;
    [|apply irrel; exact h].
  apply andb_true_iff in hc as [_ hc]; apply SourceDefEq.redR with (b':=strLitToConstructor s).
  - apply SourceLiteral.str_expansion; exact hc.
  - apply defeq_calls; exact h.
Qed.
Theorem body : forall d a b, defeqStuck mode r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold defeqStuck in h.
  destruct a; destruct b; try solve [apply irrel; exact h];
    try solve [apply eta_left; exact h]; try solve [apply eta_right; exact h];
    try solve [destruct a1; try solve [apply irrel; exact h];
      match type of h with context[match ?v with _ => _ end] => is_var v; destruct v end; apply irrel; exact h];
    try solve [destruct b1; try solve [apply irrel; exact h];
      match type of h with context[match ?v with _ => _ end] => is_var v; destruct v end; apply irrel; exact h];
    try solve [destruct l; apply irrel; exact h];
    try solve [destruct a1; try solve [apply eta_right; exact h];
      match type of h with context[match ?v with _ => _ end] => is_var v; destruct v end; apply eta_right; exact h];
    try solve [destruct b1; try solve [apply eta_left; exact h];
      match type of h with context[match ?v with _ => _ end] => is_var v; destruct v end; apply eta_left; exact h].
  - destruct (n =? n0) eqn:he; [apply Nat.eqb_eq in he; subst; apply SourceDefEq.fvar|apply irrel; exact h].
  - destruct (Name_eqb n n0) eqn:he; [apply Name_eqb_eq in he; subst|apply irrel; exact h].
    apply bind_ok in h as [ok [hu h]]; destruct ok; [|apply irrel; exact h].
    apply SourceDefEq.constant; unfold liftFueled in hu.
    destruct (UniverseCompare.isEquivList l l0) as [[|]|] eqn:hl; try discriminate; reflexivity.
  - destruct (length (getAppArgs (EApp a1 a2)) =? length (getAppArgs (EApp b1 b2)));
      destruct a1; try solve [apply applications; exact h]; try solve [apply irrel; exact h];
      destruct l; (apply applications; exact h) || (apply irrel; exact h).
  - destruct a1; try solve [apply irrel; exact h].
    destruct l as [nval|sval]; destruct l0; try solve [apply irrel; exact h].
    eapply string_right; [reflexivity|exact h].
  - destruct l as [nval|sval]; destruct b1; try solve [apply irrel; exact h];
      match type of h with context[match ?v with _ => _ end] => is_var v; destruct v end;
      try solve [apply irrel; exact h].
    eapply string_left; [reflexivity|exact h].
  - destruct l; apply eta_right; exact h.
Qed.
End Comparison.
End SourceStuck.
Print Assumptions SourceStuck.body.
