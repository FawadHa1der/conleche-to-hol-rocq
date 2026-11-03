(** Lazy delta comparison preserves both pending expressions or establishes
    equality. Actual hint dispatch, projection attempts and spine shortcuts
    are retained; recursive and primitive-step semantics are explicit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockInstall CoreLiterals CoreNative CoreReduction CoreDefEq
  SourceClaims SourceReduction SourceDefEq SourceQuick SourceConstants SourceWhnf SourceProjection.
Unset Implicit Arguments.
Module SourceDelta.
Import BlockInstallation CoreReduction CoreDefEq.
Local Opaque defeqLoopFuel.
Section Delta.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (mode : CheckMode) (r : Calls).
Hypothesis verified : verifiedChecks mode=true.
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some (CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Hypothesis defeq_calls : forall d a b, defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis infer_calls : forall d e T, infer r env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis core_calls : forall cheap d e e', whnfCore r cheap env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Definition Step d a b s := match s with
  | Eq => SourceClaims.DefEq env m phi d a b
  | Cont a' b' => SourceClaims.Red env m phi d a a' /\ SourceClaims.Red env m phi d b b'
  | Diff | Unknown => True end.
Lemma transport : forall d a b a' b' s,
  SourceClaims.Red env m phi d a a' -> SourceClaims.Red env m phi d b b' -> Step d a' b' s -> Step d a b s.
Proof.
  intros d a b a' b' s ha hb h; destruct s; cbn [Step] in *; auto.
  - destruct h as [h1 h2]; split; eapply SourceReduction.trans; eauto.
  - apply SourceDefEq.redL with (a':=a'); [exact ha|apply SourceDefEq.redR with (b':=b'); assumption].
Qed.
Lemma quick : forall d a b s, deltaQuick mode r env d a b=ret s -> Step d a b s.
Proof.
  intros d a b s h; unfold deltaQuick in h; apply bind_ok in h as [q [hq h]].
  destruct q as [[|]|]; inversion h; subst; cbn [Step]; [|exact I|split; apply SourceReduction.refl].
  eapply SourceQuick.quick; eauto.
Qed.
Lemma left : forall d a b s, deltaLeft mode r env d a b=ret s -> Step d a b s.
Proof.
  intros d a b s h; unfold deltaLeft in h; destruct (unfoldDefinition env a) as [a2|] eqn:hd;
    [|inversion h; exact I].
  apply bind_ok in h as [a3 [hw h]].
  apply transport with (a':=a3) (b':=b); [|apply SourceReduction.refl|apply quick; exact h].
  eapply SourceReduction.trans; [apply SourceWhnf.unfold; [exact definition_scope|exact hd]|apply core_calls with (cheap:=true); exact hw].
Qed.
Lemma right : forall d a b s, deltaRight mode r env d a b=ret s -> Step d a b s.
Proof.
  intros d a b s h; unfold deltaRight in h; destruct (unfoldDefinition env b) as [b2|] eqn:hd;
    [|inversion h; exact I].
  apply bind_ok in h as [b3 [hw h]].
  apply transport with (a':=a) (b':=b3); [apply SourceReduction.refl| |apply quick; exact h].
  eapply SourceReduction.trans; [apply SourceWhnf.unfold; [exact definition_scope|exact hd]|apply core_calls with (cheap:=true); exact hw].
Qed.
Lemma both : forall d a b s, deltaBoth mode r env d a b=ret s -> Step d a b s.
Proof.
  intros d a b s h; unfold deltaBoth in h.
  destruct (unfoldDefinition env a) as [a2|] eqn:ha; [|inversion h; exact I].
  destruct (unfoldDefinition env b) as [b2|] eqn:hb; [|inversion h; exact I].
  apply bind_ok in h as [a3 [hwa h]]; apply bind_ok in h as [b3 [hwb h]].
  apply transport with (a':=a3) (b':=b3); [| |apply quick; exact h];
    eapply SourceReduction.trans; [apply SourceWhnf.unfold; [exact definition_scope|exact ha]|apply core_calls with (cheap:=true); exact hwa|
      apply SourceWhnf.unfold; [exact definition_scope|exact hb]|apply core_calls with (cheap:=true); exact hwb].
Qed.
Lemma projection_attempt : forall d e e', tryUnfoldProjApp r env d e=ret (Some e') -> SourceClaims.Red env m phi d e e'.
Proof.
  intros d e e' h; unfold tryUnfoldProjApp in h; destruct (headIsProj e); [|discriminate].
  apply bind_ok in h as [e2 [hc h]]; destruct (CoreLiterals.eqExpr e2 e); inversion h; subst.
  apply core_calls with (cheap:=false); exact hc.
Qed.
Theorem step : forall d a b s, lazyDeltaStep mode r env d a b=ret s -> Step d a b s.
Proof.
  intros d a b s h; unfold lazyDeltaStep in h.
  destruct (unfoldableHead env a), (unfoldableHead env b).
  - destruct (hintLt (headHint env b) (headHint env a)); [apply left; exact h|].
    destruct (hintLt (headHint env a) (headHint env b)); [apply right; exact h|].
    apply bind_ok in h as [same [hsame h]]; destruct same; [|apply both; exact h].
    inversion h; subst; cbn [Step].
    destruct (sameRegular (headHint env a) (headHint env b) && sameConstHeads a b); [|discriminate].
    eapply SourceQuick.spine; eauto.
  - apply bind_ok in h as [bp [hp h]]; destruct bp as [b2|]; [|apply left; exact h].
    apply transport with (a':=a) (b':=b2); [apply SourceReduction.refl|apply projection_attempt; exact hp|apply quick; exact h].
  - apply bind_ok in h as [ap [hp h]]; destruct ap as [a2|]; [|apply right; exact h].
    apply transport with (a':=a2) (b':=b); [apply projection_attempt; exact hp|apply SourceReduction.refl|apply quick; exact h].
  - inversion h; exact I.
Qed.
Definition ResultClaim d a b s := match s with
  | Verdict true => SourceClaims.DefEq env m phi d a b
  | Stuck a' b' => SourceClaims.Red env m phi d a a' /\ SourceClaims.Red env m phi d b b'
  | Verdict false => True end.
Lemma result_transport : forall d a b a' b' s,
  SourceClaims.Red env m phi d a a' -> SourceClaims.Red env m phi d b b' ->
  ResultClaim d a' b' s -> ResultClaim d a b s.
Proof.
  intros d a b a' b' s ha hb h; destruct s as [[|]|a'' b'']; cbn [ResultClaim] in *; auto.
  - apply SourceDefEq.redL with (a':=a'); [exact ha|apply SourceDefEq.redR with (b':=b'); assumption].
  - destruct h as [h1 h2]; split; eapply SourceReduction.trans; eauto.
Qed.
Hypothesis offset_steps : forall d a b, defeqOffset r env d a b=ret (Some true) -> SourceClaims.DefEq env m phi d a b.
Hypothesis native_steps : forall d e e', CoreNative.reduceNat (checkerOps r) env d e=ret (Some e') -> SourceClaims.Red env m phi d e e'.
Theorem loop : forall budget d a b s, lazyDeltaReduction mode r env d budget a b=ret s -> ResultClaim d a b s.
Proof.
  induction budget as [|budget ih]; intros d a b s h; [discriminate|].
  cbn [lazyDeltaReduction] in h; apply bind_ok in h as [off [ho h]].
  destruct off as [v|].
  { inversion h; subst; destruct v; [apply offset_steps; exact ho|exact I]. }
  apply bind_ok in h as [an [han h]]; destruct an as [a2|].
  { apply bind_ok in h as [v [hv h]]; inversion h; subst; destruct v; [|exact I].
    apply SourceDefEq.redL with (a':=a2); [|apply defeq_calls; exact hv].
    destruct (eager mode || (negb (hasFvar a) && negb (hasFvar b))); [apply native_steps; exact han|discriminate]. }
  apply bind_ok in h as [bn [hbn h]]; destruct bn as [b2|].
  { apply bind_ok in h as [v [hv h]]; inversion h; subst; destruct v; [|exact I].
    apply SourceDefEq.redR with (b':=b2); [|apply defeq_calls; exact hv].
    destruct (eager mode || (negb (hasFvar a) && negb (hasFvar b))); [apply native_steps; exact hbn|discriminate]. }
  apply bind_ok in h as [q [hq h]]; pose proof (step d a b q hq) as hs.
  destruct q; cbn [Step] in hs.
  - destruct hs as [ha hb]; apply result_transport with (a':=a0) (b':=b0); [exact ha|exact hb|apply ih; exact h].
  - inversion h; subst; exact hs.
  - inversion h; exact I.
  - inversion h; subst; split; apply SourceReduction.refl.
Qed.
Hypothesis projection_steps : forall d sn i e e', reduceProjCore mode r env d sn i e=ret (Some e') ->
  SourceClaims.Red env m phi d (EProj sn i e) e'.
Theorem projection_loop : forall budget d sn i a b,
  lazyDeltaProjReduction mode r env d sn i budget a b=ret true ->
  SourceClaims.DefEq env m phi d (EProj sn i a) (EProj sn i b).
Proof.
  induction budget as [|budget ih]; intros d sn i a b h; [discriminate|].
  cbn [lazyDeltaProjReduction] in h; apply bind_ok in h as [q [hq h]].
  pose proof (step d a b q hq) as hs; destruct q; cbn [Step] in hs.
  - destruct hs as [ha hb].
    apply SourceDefEq.redL with (a':=EProj sn i a0); [apply SourceProjection.reduction; exact ha|].
    apply SourceDefEq.redR with (b':=EProj sn i b0); [apply SourceProjection.reduction; exact hb|apply ih; exact h].
  - apply SourceProjection.equality; exact hs.
  - apply bind_ok in h as [x [hx h]]; destruct x as [x|]; [|apply SourceProjection.equality; apply defeq_calls; exact h].
    apply bind_ok in h as [y [hy h]]; destruct y as [y|]; [|apply SourceProjection.equality; apply defeq_calls; exact h].
    apply SourceDefEq.redL with (a':=x); [apply projection_steps; exact hx|].
    apply SourceDefEq.redR with (b':=y); [apply projection_steps; exact hy|apply defeq_calls; exact h].
  - apply bind_ok in h as [x [hx h]]; destruct x as [x|]; [|apply SourceProjection.equality; apply defeq_calls; exact h].
    apply bind_ok in h as [y [hy h]]; destruct y as [y|]; [|apply SourceProjection.equality; apply defeq_calls; exact h].
    apply SourceDefEq.redL with (a':=x); [apply projection_steps; exact hx|].
    apply SourceDefEq.redR with (b':=y); [apply projection_steps; exact hy|apply defeq_calls; exact h].
Qed.
Theorem projection_pair : forall d a b, defeqProjPair mode r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold defeqProjPair in h; destruct a; try discriminate; destruct b; try discriminate.
  destruct (Name_eqb n n1 && (n0 =? n2)) eqn:he; try discriminate.
  apply andb_true_iff in he as [hn hi]; apply Name_eqb_eq in hn; apply PeanoNat.Nat.eqb_eq in hi; subst.
  apply projection_loop with (budget:=defeqLoopFuel); exact h.
Qed.
End Delta.
End SourceDelta.
Print Assumptions SourceDelta.step.
Print Assumptions SourceDelta.loop.
Print Assumptions SourceDelta.projection_pair.
