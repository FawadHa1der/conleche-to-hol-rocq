(** Strategy-independent tests for Hidden. The halting reduction
    uses universal programming and untypability of one fixed normal
    form. It does not require the first positive selector equation. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric ErasedRank Universal SafeBeta
  Arrows Reduction WeakHead Observe Stuck Halting Compatible Strategy Scott
  DiagonalSafety HiddenDecl HiddenCollapse HiddenSafety.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation closed := (@Arrows.scoped unit 0).

(** Every intermediate term is constant-free, even for a relation
    that permits the full set of compatible reductions. *)
Lemma ordinary_path E pat t z :
  closed t -> VParRedTS E 0 pat [] (check_run t) z -> VParRedStar (check_run t) z.
Proof.
  intros sc path. apply (proj1 (VParRedTS_vpat_empty_iff E 0 [] _ _)).
  induction path as [|x y p ih r]; [exact VRTC_rfl|].
  exact (VRTC_tail ih (pure_parallel r (stage_free (all_stages sc p)))).
Qed.

Section Programs.
Context {E:VEnv} (wf:VEnvWF E) (all:universal_programs E).

Lemma twice_program t P : closed t -> VHasType E 0 [] P prop ->
  VHasType E 0 [] (twice (render t)) P.
Proof.
  intros sc p. pose proof (VHasType_sort E 0 [] VLZero I) as x.
  pose proof (VHasType_sort E 0 [] (VLSucc VLZero) I) as a.
  assert (arrow : forall T, VHasType E 0 [] T prop ->
    VHasType E 0 [] (VForallE (VSort (VLSucc VLZero)) (vlift T)) prop).
  { intros T ty. exact (@strat_prop_product E 0 [] _ _ _ (VLSucc (VLSucc VLZero)) I a
      (VIsDefEq_weak _ (VEnvWF_closed wf) ty)). }
  pose proof (VHasType_app (@all 0 [] t _ I sc (arrow _ (arrow _ p))) x) as f.
  rewrite vinst0_vlift in f. pose proof (VHasType_app f x) as y. now rewrite vinst0_vlift in y.
Qed.

Context (bad:untypable E stuck) {pat:VPatRel} {R:VExpr -> VExpr -> Prop}
  (bounds:between E pat R) {t:Arrows.tm unit} (sc:closed t).

Theorem program_loss : loses E R (check_run t) <-> wh_halts t.
Proof.
  split.
  - intros [z [r no]]. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h _]].
    + exfalso. exact (no _ (twice_program su (strat_bottom_typed E 0 []))).
    + exact h.
  - intro h. exists stuck. exact (conj (proj2 (hits_fixed bounds sc) h) bad).
Qed.

Theorem program_safety P : VHasType E 0 [] P prop ->
  (keeps E R P (check_run t) <-> ~ wh_halts t).
Proof.
  intro p. split.
  - intros keep h. exact (@bad _ (keep stuck (proj2 (hits_fixed bounds sc) h))).
  - intros no z r. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h _]].
    + exact (twice_program su p).
    + contradiction.
Qed.
End Programs.

Section History.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (decl U v) = Some E)
  {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:between E pat R).
Let wf := VEnvDeclsWF_to_VEnvWF (step w add).

(** Include the typing of the initial state in the test. Otherwise
    a reflexive path from an untypable term would count as a failure. *)
Theorem typed_loss t P : closed t -> VHasType E 0 [] P prop ->
  (VHasType E 0 [] (check_run t) P /\ loses E R (check_run t) <->
    safe_target U v = false /\ wh_halts t).
Proof.
  intros sc p. destruct (safe_target U v) eqn:s.
  - split; [|intros [h _]; discriminate].
    intros [ty [z [r no]]]. exfalso.
    pose proof (ordinary_path sc (proj2 bounds _ _ r)) as path.
    exact (no _ (VIsDefEq_refl_r (@safe_beta_star E wf (proj2 (injectivity_exact w add) s)
      0 [] _ _ _ I path ty))).
  - pose proof (unsafe_programs w add s) as all.
    rewrite (program_loss wf all (endpoint w add) bounds sc).
    pose proof (twice_program wf all (observe_scoped sc) p). unfold check_run in *. tauto.
Qed.

Context (s:safe_target U v = false).

Theorem index_test p : closed p ->
  (forall P, VHasType E 0 [] P prop -> VHasType E 0 [] (instance p) P) /\
  (loses E R (instance p) <-> K p) /\
  (keeps E R strat_bottom (instance p) <-> ~ K p).
Proof.
  intro cp. pose proof (unsafe_programs w add s) as all.
  assert (sc:closed (Arrows.app p (code p))) by exact (conj cp (code_closed p)).
  split; [intros P ty; exact (twice_program wf all (observe_scoped sc) ty)|].
  split; [exact (program_loss wf all (endpoint w add) bounds sc)|].
  exact (program_safety wf all (endpoint w add) bounds sc (strat_bottom_typed E 0 [])).
Qed.

(** Here the observer is itself a closed source program receiving
    Scott syntax for the index p. *)
Theorem no_classifier d : closed d ->
  ~ answers code (fun p => loses E R (instance p)) d /\
  ~ answers code (fun p => keeps E R strat_bottom (instance p)) d /\
  ~ recognizes (fun p => keeps E R strat_bottom (instance p)) d.
Proof.
  intro cd. split.
  - refine (@no_extensional_decider _ _ d cd).
    intros p cp. exact (proj1 (proj2 (index_test cp))).
  - split.
    + refine (@no_negative_classifier _ _ d cd).
      intros p cp. exact (proj2 (proj2 (index_test cp))).
    + refine (@no_negative_recognizer _ _ d cd).
      intros p cp. exact (proj2 (proj2 (index_test cp))).
Qed.
End History.

Print Assumptions ordinary_path.
Print Assumptions twice_program.
Print Assumptions program_loss.
Print Assumptions program_safety.
Print Assumptions typed_loss.
Print Assumptions index_test.
Print Assumptions no_classifier.
