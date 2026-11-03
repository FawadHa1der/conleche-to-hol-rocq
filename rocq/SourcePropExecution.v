(** Infer-only proof irrelevance for the actual source recursion. The proof
    point property follows by fuel induction through Pi inference; no point
    property is supplied as a semantic callback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare
  BlockInstall MajorPreparation CoreReduction CoreInference CoreKnot CoreRigid
  SourceClaims SourcePropPoint.
Unset Implicit Arguments.
Module SourcePropExecution.
Import BlockInstallation CoreReduction CoreKnot.
Lemma ensure_sort : forall r env d e u,
  ensureSort r env d e=ret u -> whnf r env d e=ret (ESort u).
Proof.
  intros r env d e u h; unfold ensureSort in h; apply bind_ok in h as [s [hw h]].
  destruct s; try discriminate; inversion h; subst; exact hw.
Qed.
Lemma imax_zero_right : forall phi u v, Level_eval phi (LIMax u v)=0 -> Level_eval phi v=0.
Proof. intros phi u v h; cbn [Level_eval] in h; destruct (Level_eval phi v); [reflexivity|cbn in h; lia]. Qed.
Section Execution.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (mode : CheckMode) (limit : nat).
Hypothesis io_calls : forall fuel d e T, fuel<=limit -> inferIO (pureKnot mode fuel) env d e=ret T ->
  SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls : forall fuel d e e', fuel<=limit -> whnf (pureKnot mode fuel) env d e=ret e' ->
  SourceClaims.Red env m phi d e e'.
Theorem point : forall fuel d T tt u,
  fuel<=limit -> inferIO (pureKnot mode fuel) env d T=ret tt ->
  whnf (pureKnot mode fuel) env d tt=ret (ESort u) -> Level_eval phi u=0 ->
  SourcePropPoint.PropPoint env m phi d T.
Proof.
  induction fuel as [|fuel ih]; intros d T tt u hlim hi hw hu; [discriminate|].
  pose proof (io_calls (S fuel) d T tt hlim hi) as hI.
  pose proof (whnf_calls (S fuel) d tt (ESort u) hlim hw) as hR.
  assert (rigid : forall A B, tt=EForall A B -> ESort u=tt).
  { intros A B he; rewrite he in hw |- *; eapply CoreRigid.whnf_forall; exact hw. }
  destruct T; try solve [eapply SourcePropPoint.non_pi; [intros A B he; discriminate|exact hI|exact hR|exact rigid|exact hu]].
  apply SourcePropPoint.pi with (tt:=tt) (u:=u); [exact hI|exact hR|exact rigid|exact hu|].
  rewrite hereditary_io_slot in hi; unfold CoreInference.inferBodyIO,CoreInference.body in hi.
  apply bind_ok in hi as [s [hs hi]]; apply bind_ok in hi as [uA [huA hi]].
  apply bind_ok in hi as [t [ht hi]]; apply bind_ok in hi as [uB [huB hi]].
  inversion hi; subst tt.
  pose proof (CoreRigid.whnf_rigid mode (S fuel) env d (ESort (LIMax uA uB)) (ESort u) eq_refl hw) as he.
  inversion he; subst u.
  eapply ih; [lia|exact ht| |apply imax_zero_right with (u:=uA); exact hu].
  apply ensure_sort in huB; exact huB.
Qed.
Theorem proof_irrel : forall fuel d a b,
  fuel<=limit -> MajorPreparation.proofIrrel (majorCalls (pureKnot mode fuel)) env d a b=ret true ->
  SourceClaims.DefEq env m phi d a b.
Proof.
  intros fuel d a b hlim h; unfold MajorPreparation.proofIrrel in h.
  apply bind_ok in h as [ta [ha h]]; apply bind_ok in h as [tta [hta h]].
  apply bind_ok in h as [sa [hsa h]]; destruct sa; try discriminate.
  apply bind_ok in h as [okA [hu h]].
  apply bind_ok in h as [tb [hb h]]; apply bind_ok in h as [ttb [htb h]].
  apply bind_ok in h as [sb [hsb h]]; destruct sb; try discriminate.
  apply bind_ok in h as [okB [hv h]]; inversion h as [hab].
  apply andb_true_iff in hab as [haTrue hbTrue]; subst okA okB.
  assert (hzero : Level_eval phi l=0).
  { unfold liftFueled in hu; destruct (UniverseCompare.isEquiv l LZero) as [[|]|] eqn:he; try discriminate.
    exact (UniverseCompare.isEquiv_sound l LZero he phi). }
  apply SourcePropPoint.proof_irrelevance with (ta:=ta).
  - apply (io_calls fuel d a ta hlim); exact ha.
  - eapply point; [exact hlim|exact hta|exact hsa|exact hzero].
Qed.
End Execution.
End SourcePropExecution.
Print Assumptions SourcePropExecution.point.
Print Assumptions SourcePropExecution.proof_irrel.
