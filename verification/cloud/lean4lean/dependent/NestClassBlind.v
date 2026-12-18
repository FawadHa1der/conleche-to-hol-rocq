(** Simultaneously well denoted and untypable.

    An identity on a proposition always denotes pt. Consequently, when
    each list of claims is valid on its own, the two identity proofs in
    the test can be interchanged in the ConLeche interpretation. Every
    observation in NestClassContext is insensitive to disagreements
    detected by the raw LeanPort judgment, even when the lists are the
    same length and there are no universes to instantiate. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import UniverseBridge StratChain Classifier ConstantTruth
  Injectivity NestClassGuard NestClassBatch NestClassContext
  SepSetModel SepBridge SepBridgeJudgments.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation prop := (VSort VLZero).

Definition valid_claim U l :=
  VCtxWF E U (telescope l) /\ VHasType E U (telescope l) (subject l) (asserted l).

Lemma valid_self {U xs} : Forall (valid_claim U) xs -> Forall2 (agrees E U) xs xs.
Proof.
  induction 1 as [|[G T x] xs [wg h] _ ih]; [constructor|].
  constructor; [|exact ih]. unfold agrees. cbn [telescope asserted subject].
  split; [|exact (conj (VIsDefEq_isType VEnvWF_empty wg h) h)].
  clear ih h. change (VCtxWF E U G) in wg.
  induction G as [|A G rec]; [constructor|].
  destruct wg as [wg [v hA]]. exact (VIsDefEqCtx_succ (rec wg) hA).
Qed.

Section Blind.
Context {V : Type} {ST : SetTheory V}.
Variable cval : Name -> (Name -> nat) -> V.
Variable D : Env.
Variable phi : Name -> nat.
Local Abbreviation den := (interp cval D phi).
Local Abbreviation wd := (WellDenoted cval D phi).
Local Abbreviation obs := (@SameObs V ST cval D phi).

Lemma identity_at_value {U P} :
  VHasType E U [] P prop ->
  forall rho, den rho (toCon (identity_at P)) = pt /\ wd rho (toCon (identity_at P)).
Proof.
  intros h rho. pose proof (identity_at_typed h) as id.
  destruct (@transfer_typed V ST cval D phi U [] _ _ rho I id (mv_nil _ _)) as [e w].
  split; [rewrite e|exact w].
  exact (eq_pt_of_mem_univ_zero
    (proj2 (@modelEq_sound V ST (vector phi U) U [] _ _ _ I (taut_map h) rho (mv_nil _ _)))
    (proj2 (@modelEq_sound V ST (vector phi U) U [] _ _ _ I id rho (mv_nil _ _)))).
Qed.

Lemma identity_same {U P Q} :
  VHasType E U [] P prop -> VHasType E U [] Q prop ->
  obs (toCon (identity_at P)) (toCon (identity_at Q)).
Proof.
  intros hp hq. apply same_of_value; intro rho.
  - rewrite (proj1 (identity_at_value hp rho)). symmetry. exact (proj1 (identity_at_value hq rho)).
  - exact (proj2 (identity_at_value hp rho)).
  - exact (proj2 (identity_at_value hq rho)).
Qed.

Lemma closed_agreement {U x y T} :
  VIsDefEq E U [] x y T -> obs (toCon x) (toCon y).
Proof.
  intro eq.
  pose proof (@leanport_to_conleche V ST cval D phi U [] x y T I eq) as h.
  apply same_of_value; intro rho; specialize (h rho I); tauto.
Qed.

Theorem batch_observations {U xs ys} :
  Forall (valid_claim U) xs -> Forall (valid_claim U) ys ->
  obs (toCon (batch xs ys)) (toCon fixed_proof).
Proof.
  intros hl hr. pose proof (valid_self hl) as vl. pose proof (valid_self hr) as vr.
  refine (same_trans (q := toCon (batch ys ys)) _
    (closed_agreement (proj2 (@batch_equal E VEP_empty U ys ys) vr))).
  apply (same_plug (identity_same (pack_claims_forward VEP_empty vl)
    (pack_claims_forward VEP_empty vr))).
  apply plug_lam; [apply plug_app; [apply plug_keep|apply plug_hole]|apply plug_keep].
Qed.

Theorem batch_value {U xs ys} :
  Forall (valid_claim U) xs -> Forall (valid_claim U) ys ->
  forall rho, den rho (toCon (batch xs ys)) = pt /\
              wd rho (toCon (batch xs ys)) /\
              Denotes cval D phi rho (toCon (batch xs ys)) pt.
Proof.
  intros hl hr rho. pose proof (batch_observations hl hr) as eq.
  destruct (identity_at_value (strat_bottom_typed E U []) rho) as [v w].
  unfold fixed_proof in eq. rewrite (same_value eq), (same_well eq), (same_reads eq).
  split; [exact v|]. split; [exact w|]. rewrite <- v. now apply Denotes_of_WellDenoted.
Qed.

Theorem batch_context {U xs ys t u} :
  Forall (valid_claim U) xs -> Forall (valid_claim U) ys ->
  Plug (toCon (batch xs ys)) (toCon fixed_proof) t u -> obs t u.
Proof. intros hl hr. exact (same_plug (batch_observations hl hr)). Qed.
End Blind.

Print Assumptions valid_self.
Print Assumptions batch_observations.
Print Assumptions batch_value.
Print Assumptions batch_context.
