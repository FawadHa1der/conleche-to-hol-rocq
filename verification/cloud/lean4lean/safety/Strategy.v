(** A single family for weak-head and full compatible reduction.
    A strategy here denotes its relation on finite runs. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Elimination Spectrum Universal Separation Observe Stuck Guard Halting Compatible.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition between E pat (R : VExpr -> VExpr -> Prop) :=
  (forall x y, VWHRedS E 0 pat [] x y -> R x y) /\
  (forall x y, R x y -> VParRedTS E 0 pat [] x y).
Definition loses E (R : VExpr -> VExpr -> Prop) x := exists y, R x y /\ untypable E y.
Definition keeps E (R : VExpr -> VExpr -> Prop) P x :=
  forall y, R x y -> VHasType E 0 [] y P.

Lemma head_between E pat : between E pat (VWHRedS E 0 pat []).
Proof. split; intros x y h; [exact h|exact (VWHRedS_parRedS h)]. Qed.

Lemma full_between E pat : between E pat (VParRedTS E 0 pat []).
Proof. split; intros x y h; [exact (VWHRedS_parRedS h)|exact h]. Qed.

Lemma twice_moves E pat t : Arrows.scoped 0 t ->
  exists z, VWHRed E 0 pat [] (twice (render t)) z.
Proof.
  intro sc. destruct (CBN.progress sc) as [[b ->]|[u r]].
  - eexists. apply VWHR_app. apply VWHR_beta.
  - exists (twice (render u)). apply VWHR_app. apply VWHR_app. now apply render_wh.
Qed.

Section Targets.
Context {E:VEnv} {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:between E pat R)
  {t:tm unit} (sc:Arrows.scoped 0 t).

Theorem run_finishes z :
  (R (check_run t) z /\ VWHNF E 0 pat [] z) <-> (wh_halts t /\ z = stuck).
Proof.
  split.
  - intros [r n]. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|done].
    + destruct (twice_moves E pat su) as [y step]. exact (False_rect _ (n y step)).
    + exact done.
  - intros [h ->]. split; [apply (proj1 bounds); now apply twice_finish|apply stuck_normal].
Qed.

Theorem hits_fixed : R (check_run t) stuck <-> wh_halts t.
Proof.
  split; [intro p; exact (proj1 (proj1 (run_finishes _) (conj p (@stuck_normal E 0 pat []))))|].
  intro h. exact (proj1 (proj2 (run_finishes _) (conj h eq_refl))).
Qed.
End Targets.

Section RankOne.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E)
  (ev:vlevel_equiv v (VLSucc VLZero)).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).
Let one := low_one w add ev.
Context {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:between E pat R)
  {t:tm unit} (sc:Arrows.scoped 0 t).
Local Abbreviation proof := (VHasType E 0 []).

Theorem run_typed P : proof P (VSort VLZero) -> proof (check_run t) P.
Proof. intro p. exact (@twice_typed E 0 [] _ P wf one I (observe_scoped sc) p). Qed.

Theorem run_cases z : R (check_run t) z ->
  ((forall P, proof P (VSort VLZero) -> VIsDefEq E 0 [] (check_run t) z P) /\
    exists y, VWHRed E 0 pat [] z y) \/
  (wh_halts t /\ z = stuck /\ untypable E z /\ VWHNF E 0 pat [] z).
Proof.
  intro r. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h ->]].
  - left. split; [|exact (twice_moves E pat su)].
    intros P p. exact (VDF_proofIrrel p (run_typed p) (@twice_typed E 0 [] _ P wf one I su p)).
  - right. exact (conj h (conj eq_refl (conj (stuck_untyped w add ev) (@stuck_normal E 0 pat [])))).
Qed.

Theorem loses_exact : loses E R (check_run t) <-> wh_halts t.
Proof.
  split.
  - intros [z [r bad]]. destruct (run_cases r) as [[ty _]|[h _]]; [|exact h].
    exact (False_rect _ (bad strat_bottom (VIsDefEq_refl_r (ty _ (strat_bottom_typed E 0 []))))).
  - intro h. exists stuck. exact (conj (proj2 (hits_fixed bounds sc) h) (stuck_untyped w add ev)).
Qed.

Theorem keeps_exact P : proof P (VSort VLZero) ->
  (keeps E R P (check_run t) <-> ~ wh_halts t).
Proof.
  intro p. split.
  - intros safe h. destruct (proj2 loses_exact h) as [z [r bad]]. exact (bad P (safe z r)).
  - intros no z r. destruct (run_cases r) as [[eq _]|[h _]].
    + exact (VIsDefEq_refl_r (eq P p)).
    + contradiction.
Qed.

(** Reachability separates programs even when conversion does not. *)
Theorem observable_gap P : proof P (VSort VLZero) ->
  VIsDefEq E 0 [] (check_run identity) (check_run omega) P /\
  loses E R (check_run identity) /\ keeps E R P (check_run omega).
Proof.
  intro p.
  assert (ci : Arrows.scoped 0 identity) by apply le_n.
  assert (co : Arrows.scoped 0 omega) by (repeat split; apply le_n).
  split.
  - exact (VDF_proofIrrel p (@twice_typed E 0 [] _ P wf one I (observe_scoped ci) p)
      (@twice_typed E 0 [] _ P wf one I (observe_scoped co) p)).
  - split.
    + exists stuck. split; [|exact (stuck_untyped w add ev)].
      apply (proj2 (hits_fixed bounds ci)). exists identity.
      split; [exact VRTC_rfl|intros u r; inversion r].
    + intros z r. destruct (stage_cases co (proj2 bounds _ _ r)) as [[u [su ->]]|[h _]].
      * exact (@twice_typed E 0 [] _ P wf one I su p).
      * destruct (proj1 (halts_exact E 0 pat [] omega) h) as [x [path n]].
        exact (False_rect _ (all_omega_diverges path n)).
Qed.
End RankOne.

Print Assumptions head_between.
Print Assumptions full_between.
Print Assumptions twice_moves.
Print Assumptions run_finishes.
Print Assumptions hits_fixed.
Print Assumptions run_typed.
Print Assumptions run_cases.
Print Assumptions loses_exact.
Print Assumptions keeps_exact.
Print Assumptions observable_gap.
