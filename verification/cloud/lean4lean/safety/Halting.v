(** A fixed failure of preservation suffices for a many-one reduction.
    All runs are raw weak-head runs with any chosen pattern relation. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Elimination Spectrum Universal Separation Observe Stuck Guard.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition delay t := guard (observe t).
Definition instrument t := delay t trigger.

Lemma observe_only t : Arrows.scoped 0 t -> returns_I (observe t).
Proof. intros sc h. exact (observe_returns sc (observe_reflect sc h)). Qed.

Lemma observe_exact t : Arrows.scoped 0 t -> (wh_halts (observe t) <-> wh_halts t).
Proof.
  intro sc. split; [apply observe_reflect; exact sc|].
  intro h. exists identity. split; [exact (observe_returns sc h)|intros z k; inversion k].
Qed.

Theorem delay_exact E U pat G t x P bad :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G -> Arrows.scoped 0 t ->
  VHasType E U G P (VSort VLZero) -> VHasType E U G x P ->
  (forall y, VHasType E U G y P -> ~ bad y) ->
  (reaches E U pat G bad (delay t x) <-> wh_halts t /\ reaches E U pat G bad x).
Proof.
  intros wf one wg sc p tx apart. unfold delay.
  rewrite (@guard_reaches E U pat G _ x _ bad wf one wg (observe_scoped sc)
    (observe_only sc) p tx apart), (observe_exact sc). reflexivity.
Qed.

Definition untypable E (x:VExpr) := forall T, ~ VHasType E 0 [] x T.
Definition fails E pat := reaches E 0 pat [] (untypable E).
Definition safe_at E pat P e :=
  forall z, VWHRedS E 0 pat [] e z -> VHasType E 0 [] z P.

Theorem instrument_pure t : constant_free (instrument t).
Proof. exact (conj (render_free _) (conj (render_free dup) I)). Qed.

Lemma trigger_paths E pat z :
  VWHRedS E 0 pat [] trigger z -> z = trigger \/ z = stuck.
Proof.
  induction 1 as [|y z _ [->| ->] h]; [now left| |].
  - right. inversion h as [f g x r|f x z' major _| |p r e m n _ pm _]; subst.
    + exfalso. exact (VWHNF_lam r).
    + exfalso. exact (VIsMajorPremise_lam major).
    + reflexivity.
    + exfalso. exact (VPatternMatches_not_app_lam _ _ _ _ _ _ pm).
  - exfalso. exact (stuck_normal h).
Qed.

Lemma before_fire E pat t u :
  Arrows.scoped 0 t -> VRTClosure wh_step (observe t) u ->
  Arrows.scoped 0 u /\ exists v, VWHRed E 0 pat [] (guard u trigger) v.
Proof.
  intros sc r.
  assert (p : VWHRedS E 0 pat [] (render (observe t)) (render u)).
  { apply weak_head_image. now exists u. }
  destruct (wh_scoped (observe_scoped sc) p) as [v [sv eq]].
  apply render_inj in eq. subst v. split; [exact sv|].
  destruct (CBN.progress sv) as [[b ->]|[y s]].
  - eexists. apply VWHR_beta.
  - exists (guard y trigger). exact (VWHR_app trigger (render_wh E 0 pat [] s)).
Qed.

Section Run.
Context {E:VEnv} (pat:VPatRel) {t:tm unit} (sc:Arrows.scoped 0 t).
Local Abbreviation path := (VWHRedS E 0 pat []).
Local Abbreviation normal := (VWHNF E 0 pat []).

Theorem instrument_paths z :
  path (instrument t) z <->
  (exists u, VRTClosure wh_step (observe t) u /\ guard u trigger = z) \/
  (wh_halts t /\ (z = trigger \/ z = stuck)).
Proof.
  unfold instrument, delay.
  rewrite (@guard_paths E 0 pat [] _ trigger z (observe_only sc)), (observe_exact sc).
  split; intros [h|[h r]]; try (now left).
  - right. exact (conj h (trigger_paths r)).
  - right. split; [exact h|]. destruct r as [->| ->]; [exact VRTC_rfl|].
    exact (VRTC_single (fire E pat)).
Qed.

Theorem final_exact z :
  path (instrument t) z /\ normal z <-> wh_halts t /\ z = stuck.
Proof.
  split.
  - intros [r n]. apply instrument_paths in r.
    destruct r as [[u [p <-]]|[h [->|eq]]].
    + destruct (proj2 (before_fire E pat sc p)) as [v s]. exact (False_rect _ (n v s)).
    + exact (False_rect _ (n _ (fire E pat))).
    + now split.
  - intros [h ->]. split; [apply instrument_paths; tauto|apply stuck_normal].
Qed.

Theorem instrument_halts :
  target_halts E 0 pat [] (instrument t) <-> wh_halts t.
Proof.
  split; [intros [z p]; exact (proj1 (proj1 (final_exact z) p))|].
  intro h. exists stuck. now apply final_exact.
Qed.
End Run.

Section Failure.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E)
  (ev:vlevel_equiv v (VLSucc VLZero)).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).
Let one := low_one w add ev.
Context {t:tm unit} (sc:Arrows.scoped 0 t).
Local Abbreviation proof := (VHasType E 0 []).

Theorem trigger_prop P : proof P (VSort VLZero) -> proof trigger P.
Proof.
  intro p. exact (@prop_cast E wf one 0 [] _ _ _ I
    (strat_bottom_typed E 0 []) p (trigger_typed wf one)).
Qed.

Theorem instrument_typed P : proof P (VSort VLZero) -> proof (instrument t) P.
Proof.
  intro p. exact (@guard_typed E 0 [] _ _ _ wf one I (observe_scoped sc) p (trigger_prop p)).
Qed.

Theorem reduction pat : fails E pat (instrument t) <-> wh_halts t.
Proof.
  unfold fails, instrument.
  rewrite (@delay_exact E 0 pat [] t trigger strat_bottom (untypable E) wf one I sc
    (strat_bottom_typed E 0 []) (trigger_typed wf one) (fun y ty no => no strat_bottom ty)).
  split; [tauto|]. intro h. split; [exact h|].
  exists stuck. exact (conj (VRTC_single (fire E pat)) (stuck_untyped w add ev)).
Qed.

(** This constructive dichotomy covers every finite prefix. In the
    first case all proposition typings hold and evaluation can proceed. *)
Theorem prefix_exact pat z :
  VWHRedS E 0 pat [] (instrument t) z ->
  ((forall P, proof P (VSort VLZero) -> proof z P) /\
    exists y, VWHRed E 0 pat [] z y) \/
  (wh_halts t /\ z = stuck /\ untypable E z /\ VWHNF E 0 pat [] z).
Proof.
  intro r. apply (instrument_paths pat sc) in r.
  destruct r as [[u [p <-]]|[h [->| ->]]].
  - destruct (before_fire E pat sc p) as [su step]. left. split; [|exact step].
    intros P ty. exact (@guard_typed E 0 [] _ _ _ wf one I su ty (trigger_prop ty)).
  - left. split; [apply trigger_prop|]. exact (ex_intro _ _ (fire E pat)).
  - right. exact (conj h (conj eq_refl (conj (stuck_untyped w add ev) (@stuck_normal E 0 pat [])))).
Qed.

Theorem safety_exact pat P : proof P (VSort VLZero) ->
  (safe_at E pat P (instrument t) <-> ~ wh_halts t).
Proof.
  intro p. split.
  - intros safe h. destruct (proj2 (reduction pat) h) as [z [r bad]]. exact (bad P (safe z r)).
  - intros no z r. destruct (prefix_exact r) as [[ty _]|[h _]].
    + exact (ty P p).
    + contradiction.
Qed.
End Failure.

Print Assumptions observe_only.
Print Assumptions observe_exact.
Print Assumptions delay_exact.
Print Assumptions instrument_pure.
Print Assumptions trigger_paths.
Print Assumptions before_fire.
Print Assumptions instrument_paths.
Print Assumptions final_exact.
Print Assumptions instrument_halts.
Print Assumptions trigger_prop.
Print Assumptions instrument_typed.
Print Assumptions reduction.
Print Assumptions prefix_exact.
Print Assumptions safety_exact.
