(** Generalize the two inert arguments of Compatible to an arbitrary
    numeral level. A fixed low endpoint need not survive a change of
    elimination target. No semantic assumptions enter the path analysis. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric StratClosed Spectrum Universal Observe Stuck Guard Halting
  Compatible Strategy Scott DiagonalSafety.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).
Section Probe.
Variable n:nat.
Local Abbreviation high := (VSort (strat_numeral n)).
Definition endpoint := VApp high high.
Definition expose e := VApp (VApp e high) high.
Definition run t := expose (render (observe t)).

Lemma expose_free t : constant_free (expose (render t)).
Proof. exact (conj (conj (render_free t) I) I). Qed.

Lemma expose_typed E t P :
  VEnvWF E -> at_number E 1 -> Arrows.scoped 0 t ->
  VHasType E 0 [] P prop -> VHasType E 0 [] (expose (render t)) P.
Proof.
  intros wf one sc p.
  pose proof (VHasType_sort E 0 [] _ (strat_numeral_wf n)) as ty.
  pose proof (VHasType_sort E 0 [] _ (strat_numeral_wf (S n))) as a.
  assert (wg:VCtxWF E 0 []) by exact I.
  assert (arrow : forall B, VHasType E 0 [] B prop ->
    VHasType E 0 [] (VForallE (VSort (strat_numeral (S n))) (vlift B)) prop).
  { intros B b. exact (strat_prop_product (VIsDefEq_sort_r wf wg a) a
      (VIsDefEq_weak _ (VEnvWF_closed wf) b)). }
  pose proof (render_prop wf one wg sc (arrow _ (arrow _ p))) as r.
  pose proof (VHasType_app r ty) as f. rewrite vinst0_vlift in f.
  pose proof (VHasType_app f ty) as out. now rewrite vinst0_vlift in out.
Qed.

Section Path.
Context {E:VEnv} {t:tm unit} (sc:Arrows.scoped 0 t).
Local Abbreviation par := (VParRedTS E 0 vpat_empty []).
Definition stage z :=
  (exists e, par (render (observe t)) e /\ z = expose e) \/
  (wh_halts t /\ z = endpoint).

Lemma stage_free z : stage z -> constant_free z.
Proof.
  intros [[e [p ->]]|[_ ->]].
  - apply parallel_image in p. destruct p as [u [_ <-]]. apply expose_free.
  - exact (conj I I).
Qed.

Lemma stage_step x z : stage x -> VParRed x z -> stage z.
Proof.
  intros [[e [p ->]]|[h ->]] r.
  - inversion r as [| | |f g a a' r1 r2| | |]; subst.
    inversion r2; subst.
    inversion r1 as [| | |f' g' a b rf ra| | |A b b' x' y rb rx]; subst.
    + inversion ra; subst. left. exists g'. split; [|reflexivity].
      exact (VRTC_tail p (proj2 (VParRedT_vpat_empty_iff E 0 [] _ _) rf)).
    + destruct (return_rigid sc p) as [halt ->].
      inversion rb; subst. inversion rx; subst. right. exact (conj halt eq_refl).
  - inversion r as [| | |f g a a' r1 r2| | |]; subst.
    inversion r1; subst. inversion r2; subst. right. exact (conj h eq_refl).
Qed.

Theorem all_stages pat z : VParRedTS E 0 pat [] (run t) z -> stage z.
Proof.
  induction 1 as [|x y _ ih h].
  - left. eexists. exact (conj VRTC_rfl eq_refl).
  - exact (stage_step ih (proj1 (VParRedT_vpat_empty_iff E 0 [] _ _)
      (pure_parallel h (stage_free ih)))).
Qed.

Theorem stage_cases pat z : VParRedTS E 0 pat [] (run t) z ->
  (exists u, Arrows.scoped 0 u /\ z = expose (render u)) \/
  (wh_halts t /\ z = endpoint).
Proof.
  intro p. destruct (all_stages p) as [[e [r ->]]|h]; [|now right].
  destruct (parallel_scoped (observe_scoped sc) r) as [u [su <-]].
  left. now exists u.
Qed.
End Path.

Theorem expose_finish E pat t :
  Arrows.scoped 0 t -> wh_halts t -> VWHRedS E 0 pat [] (run t) endpoint.
Proof.
  intros sc halt. exact (VWHRedS_app high (guard_return E 0 pat [] high (observe_returns sc halt))).
Qed.


Section Test.
Context {E:VEnv} {pat:VPatRel} {R:VExpr -> VExpr -> Prop}
  (bounds:between E pat R) {t:tm unit} (sc:Arrows.scoped 0 t).

Theorem reaches : R (run t) endpoint <-> wh_halts t.
Proof.
  split.
  - intro h. destruct (stage_cases sc (proj2 bounds _ _ h)) as [[u [_ e]]|[halt _]].
    + discriminate.
    + exact halt.
  - intro halt. exact (proj1 bounds _ _ (expose_finish E pat sc halt)).
Qed.

Context (wf:VEnvWF E) (one:at_number E 1) (bad:untypable E endpoint).

Theorem failure : loses E R (run t) <-> wh_halts t.
Proof.
  split.
  - intros [z [p b]]. destruct (stage_cases sc (proj2 bounds _ _ p)) as [[u [su ->]]|[h _]].
    + exfalso. exact (b _ (expose_typed wf one su (strat_bottom_typed E 0 []))).
    + exact h.
  - intro h. exists endpoint. exact (conj (proj2 reaches h) bad).
Qed.

Theorem preservation P : VHasType E 0 [] P prop ->
  (keeps E R P (run t) <-> ~ wh_halts t).
Proof.
  intro p. split.
  - intros preserved h. exact (bad (preserved _ (proj2 reaches h))).
  - intros no z r. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h _]].
    + exact (expose_typed wf one su p).
    + contradiction.
Qed.
End Test.

Definition index p := run (app p (code p)).
Section Tests.
Context {E:VEnv} {pat:VPatRel} {R:VExpr -> VExpr -> Prop}
  (bounds:between E pat R) (wf:VEnvWF E) (one:at_number E 1) (bad:untypable E endpoint).
Local Abbreviation closed := (@Arrows.scoped unit 0).

Theorem index_law p : closed p ->
  (forall P, VHasType E 0 [] P prop -> VHasType E 0 [] (index p) P) /\
  (R (index p) endpoint <-> K p) /\ (loses E R (index p) <-> K p) /\
  (keeps E R strat_bottom (index p) <-> ~ K p).
Proof.
  intro cp. assert (c : closed (app p (code p))) by exact (conj cp (code_closed p)).
  split; [intros P ty; exact (expose_typed wf one (observe_scoped c) ty)|].
  split; [exact (reaches bounds c)|].
  split; [exact (failure bounds c wf one bad)|].
  exact (preservation bounds c wf one bad (strat_bottom_typed E 0 [])).
Qed.
Theorem no_failure_classifier d : closed d ->
  ~ answers code (fun p => loses E R (index p)) d.
Proof.
  refine (@no_extensional_decider _ _ d).
  intros p cp. exact (proj1 (proj2 (proj2 (index_law cp)))).
Qed.

Theorem no_safety_classifier d : closed d ->
  ~ answers code (fun p => keeps E R strat_bottom (index p)) d.
Proof.
  refine (@no_negative_classifier _ _ d).
  intros p cp. exact (proj2 (proj2 (proj2 (index_law cp)))).
Qed.

Theorem no_safety_recognizer d : closed d ->
  ~ recognizes (fun p => keeps E R strat_bottom (index p)) d.
Proof.
  refine (@no_negative_recognizer _ _ d).
  intros p cp. exact (proj2 (proj2 (proj2 (index_law cp)))).
Qed.
End Tests.
End Probe.
Print Assumptions expose_free.
Print Assumptions expose_typed.
Print Assumptions stage_free.
Print Assumptions stage_step.
Print Assumptions all_stages.
Print Assumptions stage_cases.
Print Assumptions expose_finish.
Print Assumptions reaches.
Print Assumptions failure.
Print Assumptions preservation.
Print Assumptions index_law.
Print Assumptions no_failure_classifier.
Print Assumptions no_safety_classifier.
Print Assumptions no_safety_recognizer.
