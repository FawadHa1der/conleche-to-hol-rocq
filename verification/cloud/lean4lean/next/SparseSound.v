(** Soundness of the sparse graph interpretation for the declarative
    relation of LeanPort. A value may belong to several universes.
    Interpretation depends only on the expression and the assignment.
    The assumptions on extra equations are explicit, even for equations
    between applications of constants. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import StratClosed StratPositive GenericRank Spectrum
  SelectorTheory Conservative SparseGraph SparseUniverse SparseEval.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Interpretation.
Context (n : nat) (ls : list nat).

Fixpoint Env (G : list VExpr) (s : Assignment) : Prop :=
  match G with
  | [] => True
  | A :: H => Env H (tail s) /\ El (eval n ls (tail s) A) (s 0)
  end.

Definition Valid G e f A :=
  forall s, Env G s -> eqv (eval n ls s e) (eval n ls s f) /\
    El (eval n ls s A) (eval n ls s e).

Lemma empty_el A : El A (fun _ => False).
Proof. split; [intros t h|intros t z h]; contradiction. Qed.

Lemma env_empty G : Env G (fun _ _ => False).
Proof. induction G; [exact I|split; [exact IHG|apply empty_el]]. Qed.

Lemma env_cons G s A x :
  Env G s -> El (eval n ls s A) x -> Env (A :: G) (push s x).
Proof. intros g a. exact (conj g a). Qed.

Lemma env_lookup G i A :
  VLookup G i A -> Valid G (VBVar i) (VBVar i) A.
Proof.
  induction 1 as [A G|A G i B d ih]; intros s [g a]; split; try refine (@eqv_refl _).
  - eapply El_congr; [apply eqv_sym; apply eval_lift|refine (@eqv_refl _)|exact a].
  - eapply El_congr; [apply eqv_sym; apply eval_lift|refine (@eqv_refl _)|exact (proj2 (ih _ g))].
Qed.

Lemma valid_sym G e f A : Valid G e f A -> Valid G f e A.
Proof.
  intros h s g. destruct (h _ g) as [q t]. split; [now apply eqv_sym|].
  eapply El_congr; [refine (@eqv_refl _)|exact q|exact t].
Qed.

Lemma valid_trans G e f k A :
  Valid G e f A -> Valid G f k A -> Valid G e k A.
Proof.
  intros h l s g. destruct (h _ g) as [q t]. split; [|exact t].
  eapply eqv_trans; [exact q|exact (proj1 (l _ g))].
Qed.

Lemma valid_sort G u v : vlevel_equiv u v ->
  Valid G (VSort u) (VSort v) (VSort (VLSucc u)).
Proof.
  intros h s g. split; [cbn [eval]; rewrite h; refine (@eqv_refl _)|apply u_sort].
Qed.

(** Every decoded type contains the empty value. This justifies the
    signature lookup rule without any assumption on the signature.
    Additional equations must still hold under this interpretation. *)
Lemma valid_const G c us vs A : Valid G (VConst c us) (VConst c vs) A.
Proof.
  intros s g. split; [refine (@eqv_refl _)|]. apply empty_el.
Qed.

Lemma valid_app G A B f k x y :
  Valid G f k (VForallE A B) -> Valid G x y A ->
  Valid G (VApp f x) (VApp k y) (vinst0 B x).
Proof.
  intros h a s g. destruct (h _ g) as [q t]. destruct (a _ g) as [p r].
  split; [exact (@app_congr _ _ _ _ q p)|].
  eapply El_congr; [apply eqv_sym; apply eval_inst|refine (@eqv_refl _)|].
  exact (@app_el _ _ _ _ (@eval_cont n ls s B) t r).
Qed.

Lemma valid_lam G A C e f u B :
  Valid G A C (VSort u) -> Valid (A :: G) e f B ->
  Valid G (VLam A e) (VLam C f) (VForallE A B).
Proof.
  intros h a s g. cbn [eval]. split.
  - eapply lam_congr; [exact (proj1 (h _ g))| |apply eval_cont].
    intros x t. exact (proj1 (a _ (env_cons g t))).
  - apply lam_el; [apply eval_cont|].
    intros x t. exact (proj2 (a _ (env_cons g t))).
Qed.

Lemma valid_pi G A C B D u v :
  Valid G A C (VSort u) -> Valid (A :: G) B D (VSort v) ->
  Valid G (VForallE A B) (VForallE C D) (VSort (VLIMax u v)).
Proof.
  intros h a s g. cbn [eval]. split.
  - eapply pi_congr; [exact (proj1 (h _ g))| |apply eval_cont].
    intros x t. exact (proj1 (a _ (env_cons g t))).
  - eapply u_pi; [exact (proj2 (h _ g))|].
    intros x t. exact (proj2 (a _ (env_cons g t))).
Qed.

Lemma valid_conv G A B e f u :
  Valid G A B (VSort u) -> Valid G e f A -> Valid G e f B.
Proof.
  intros h l s g. destruct (l _ g) as [q t]. split; [exact q|].
  eapply El_congr; [exact (proj1 (h _ g))|refine (@eqv_refl _)|exact t].
Qed.

(** Beta requires a valid argument. Eta requires membership of the
    function in the decoded product. Both follow directly from the
    ordinary declarative premises. *)
Lemma valid_beta G A e x B :
  Valid (A :: G) e e B -> Valid G x x A ->
  Valid G (VApp (VLam A e) x) (vinst0 e x) (vinst0 B x).
Proof.
  intros h a s g. pose proof (proj2 (a _ g)) as t.
  pose proof (@beta _ _ _ (@eval_cont n ls s e) t) as b. split.
  - eapply eqv_trans; [exact b|apply eqv_sym; apply eval_inst].
  - eapply El_congr; [apply eqv_sym; apply eval_inst|apply eqv_sym; exact b|].
    exact (proj2 (h _ (env_cons g t))).
Qed.

Lemma valid_eta G e A B :
  Valid G e e (VForallE A B) ->
  Valid G (VLam A (VApp (vlift e) (VBVar 0))) e (VForallE A B).
Proof.
  intros h s g. pose proof (proj2 (h _ g)) as t.
  assert (q : eqv (eval n ls s (VLam A (VApp (vlift e) (VBVar 0)))) (eval n ls s e)).
  { eapply eqv_trans; [|exact (@eta _ _ _ (@eval_cont n ls s B) t)].
    apply eqv_sym. cbn [eval]. eapply lam_congr; [refine (@eqv_refl _)| |].
    - intros x a. apply app_congr;
        [apply eqv_sym; exact (@eval_lift n ls (push s x) e)|refine (@eqv_refl _)].
    - exact (@eval_cont n ls s (VApp (vlift e) (VBVar 0))). }
  split; [exact q|]. eapply El_congr; [refine (@eqv_refl _)|apply eqv_sym; exact q|exact t].
Qed.

Lemma valid_thin G A x y u :
  vlevel_eval ls u <= n -> Valid G A A (VSort u) ->
  Valid G x x A -> Valid G y y A -> Valid G x y A.
Proof.
  intros low a h l s g. split; [|exact (proj2 (h _ g))].
  exact (@u_thin n _ _ _ _ low (proj2 (a _ g)) (proj2 (h _ g)) (proj2 (l _ g))).
Qed.

Theorem valid_selectors G v :
  vlevel_eval ls v <= n ->
  Valid G (projection v 1) (projection v 0) (projection_type v).
Proof.
  intro low.
  pose proof (@valid_sort G v v (vlevel_equiv_refl _)) as S.
  pose proof (env_lookup (VLookupZero (VSort v) G)) as X.
  pose proof (env_lookup (VLookupSucc (VBVar 0) (VLookupZero (VSort v) G))) as X'.
  pose proof (env_lookup
    (VLookupSucc (VBVar 1) (VLookupSucc (VBVar 0) (VLookupZero (VSort v) G)))) as X''.
  pose proof (env_lookup
    (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) (VSort v :: G)))) as x.
  pose proof (env_lookup (VLookupZero (VBVar 1) (VBVar 0 :: VSort v :: G))) as y.
  exact (valid_lam S (valid_lam X (valid_lam X' (valid_thin low X'' x y)))).
Qed.
End Interpretation.

Definition valid_rules (n : nat) (E : VEnv) :=
  forall W G df ks ls, venv_defeqs E df ->
    Forall (vlevel_wf W) ks -> length ks = vdf_uvars df ->
    Valid n ls G (vinstL ks (vdf_lhs df)) (vinstL ks (vdf_rhs df))
      (vinstL ks (vdf_type df)).

Theorem sparse_sound {n E W G e f A} :
  valid_rules n E -> VIsDefEq E W G e f A -> forall ls, Valid n ls G e f A.
Proof.
  intros rules h ls. induction h.
  - now apply env_lookup.
  - now apply valid_sym.
  - eapply valid_trans; eassumption.
  - now apply valid_sort.
  - apply valid_const.
  - eapply valid_app; eassumption.
  - eapply valid_lam; eassumption.
  - eapply valid_pi; eassumption.
  - eapply valid_conv; eassumption.
  - eapply valid_beta; eassumption.
  - now apply valid_eta.
  - eapply valid_thin; [|exact IHh1|exact IHh2|exact IHh3]. apply Nat.le_0_l.
  - eapply rules; eassumption.
Qed.

Lemma minimal_rules {n W v} :
  (forall ls, vlevel_eval ls v <= n) -> valid_rules n (minimal W v).
Proof.
  intros bound U G df ks ls [->|[]] _ _.
  apply (@valid_selectors n ls G (vlevel_inst ks v)).
  rewrite vlevel_inst_eval. apply bound.
Qed.

(** A related pair in the generic context suffices to refute the
    next selector. No common type is assumed for an untyped equality
    witness. The passage to [generic_rank] recovers one. *)
Theorem sparse_next {n E} :
  VEnvWF E -> valid_rules n E -> ~ at_number E (S n).
Proof.
  intros wf rules sel. set (v := strat_numeral (S n)).
  pose proof (@erased_generic E 0 v (strat_numeral_wf (S n))
    (@numeric_erasure E (S n) 0 wf sel)) as test.
  destruct (u_split n) as [x [y [a [b apart]]]].
  set (s := fun _ : nat => x).
  assert (base : El (eval n [] s (VSort v)) (U n n)).
  { cbn [eval]. unfold v. rewrite strat_numeral_eval. apply u_sort. }
  pose proof (@env_cons n [] [] s (VSort v) _ I base) as g.
  pose proof (@env_cons n [] _ _ (VBVar 0) x g a) as h.
  pose proof (@env_cons n [] _ _ (VBVar 1) y h b) as k.
  exact (apart (proj1 (sparse_sound rules test k))).
Qed.

Theorem sparse_upper {n E k} :
  VEnvWF E -> valid_rules n E -> at_number E k -> k <= n.
Proof.
  intros wf rules sel. destruct (le_lt_dec k n); [assumption|].
  exfalso. exact (sparse_next wf rules (@downward E k (S n) wf ltac:(lia) sel)).
Qed.

Theorem minimal_upper {n W v k} :
  vlevel_wf W v -> (forall ls, vlevel_eval ls v <= n) ->
  at_number (minimal W v) k -> k <= n.
Proof. intros w bound. exact (@sparse_upper n _ k (minimal_wf w) (minimal_rules bound)). Qed.

Corollary minimal_strict n :
  ~ at_number (minimal 0 (strat_numeral n)) (S n).
Proof.
  refine (@sparse_next n _ (minimal_wf (strat_numeral_wf n)) _).
  apply minimal_rules. intro ls. rewrite strat_numeral_eval. reflexivity.
Qed.

Print Assumptions empty_el.
Print Assumptions env_empty.
Print Assumptions env_cons.
Print Assumptions env_lookup.
Print Assumptions valid_sym.
Print Assumptions valid_trans.
Print Assumptions valid_sort.
Print Assumptions valid_const.
Print Assumptions valid_app.
Print Assumptions valid_lam.
Print Assumptions valid_pi.
Print Assumptions valid_conv.
Print Assumptions valid_beta.
Print Assumptions valid_eta.
Print Assumptions valid_thin.
Print Assumptions valid_selectors.
Print Assumptions sparse_sound.
Print Assumptions minimal_rules.
Print Assumptions sparse_next.
Print Assumptions sparse_upper.
Print Assumptions minimal_upper.
Print Assumptions minimal_strict.
