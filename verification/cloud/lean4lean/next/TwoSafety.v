(** The same closed test separates preservation at ranks two and three.
    Its weak-head and compatible paths are those of Compatible and
    Strategy, independent of the equations in the environment. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Diagonal StrengthClosed Spectrum Universal Stuck Halting Observe
  Compatible Strategy Scott DiagonalSafety Pullback TransferRule Overlap TwoSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).
Local Abbreviation closed := (@Arrows.scoped unit 0).

(** The rank-two selector confuses Prop with some products.
    To type an application headed by a sort one must instead convert
    a *successor* sort to a product. Pull the whole typing derivation
    back first, so even a separate hypothesis of rank uniqueness in
    the original environment is unnecessary. *)
Theorem pull_sort_app E U G u x T :
  Pull E selector_env -> VCtxWF E U G ->
  ~ VHasType E U G (VApp (VSort u) x) T.
Proof.
  intros pull wg ty.
  destruct (pull _ _ _ _ _ wg ty) as [f [K [m [wk e]]]].
  rewrite !(cm_app m), !(cm_sort m) in e.
  destruct (VHasType_app_inv selector_wf wk e) as [A [B [ts _]]].
  destruct (peel_cast selector_wf wk (proj1 (VIsDefEqStrong_hasType'
    (VIsDefEq_strong selector_wf wk ts)))) as [S [core path]].
  inversion core; subst.
  destruct (rank_cast selector_wf (@selector_rank) wk path) as [l eq].
  exact (@selector_sort_pi U _ (VLSucc l') A B [] wk (Nat.lt_0_succ _) (ex_intro _ (VSort l) eq)).
Qed.

Corollary two_stuck E : Factor selector_env E -> untypable E stuck.
Proof. intros fac T. exact (@pull_sort_app E 0 [] _ _ T (factor_pull fac) I). Qed.

(** The two laws below isolate the only environment-dependent endpoint.
    They also hold outside the family of inductive histories. *)
Section Laws.
Context {E:VEnv} (wf:VEnvWF E) (one:at_number E 1)
  {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:Strategy.between E pat R)
  {t:tm unit} (sc:closed t).
Local Abbreviation proof := (VHasType E 0 []).

Lemma check_typed P : proof P prop -> proof (check_run t) P.
Proof. intro p. exact (@twice_typed E 0 [] _ P wf one I (observe_scoped sc) p). Qed.

Theorem failure_law :
  loses E R (check_run t) <-> wh_halts t /\ untypable E stuck.
Proof.
  split.
  - intros [z [r bad]]. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h ->]].
    + exfalso. exact (bad _ (@twice_typed E 0 [] _ _ wf one I su (strat_bottom_typed E 0 []))).
    + now split.
  - intros [h bad]. exists stuck. exact (conj (proj2 (hits_fixed bounds sc) h) bad).
Qed.

Theorem safety_law P : proof P prop ->
  (keeps E R P (check_run t) <-> (wh_halts t -> proof stuck P)).
Proof.
  intro p. split.
  - intros safe h. exact (safe stuck (proj2 (hits_fixed bounds sc) h)).
  - intros endpoint z r.
    destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h ->]].
    + exact (@twice_typed E 0 [] _ _ wf one I su p).
    + exact (endpoint h).
Qed.

Theorem two_loses : Factor selector_env E ->
  (loses E R (check_run t) <-> wh_halts t).
Proof. intro fac. rewrite failure_law. split; [tauto|intro h; exact (conj h (two_stuck fac))]. Qed.

Theorem two_keeps P : Factor selector_env E -> proof P prop ->
  (keeps E R P (check_run t) <-> ~ wh_halts t).
Proof.
  intros fac p. rewrite (safety_law p). split.
  - intros safe h. exact (two_stuck fac (safe h)).
  - intros no h. contradiction.
Qed.
End Laws.

Section Index.
Context {E:VEnv} (wf:VEnvWF E) (one:at_number E 1) (fac:Factor selector_env E)
  {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:Strategy.between E pat R).

Theorem two_index p : closed p ->
  (forall P, VHasType E 0 [] P prop -> VHasType E 0 [] (instance p) P) /\
  (R (instance p) stuck <-> K p) /\ (loses E R (instance p) <-> K p) /\
  (keeps E R strat_bottom (instance p) <-> ~ K p).
Proof.
  intro cp. assert (c : closed (Arrows.app p (Scott.code p))) by exact (conj cp (code_closed p)).
  split; [intros P ty; exact (check_typed wf one c ty)|].
  split; [exact (hits_fixed bounds c)|].
  split; [exact (two_loses wf one bounds c fac)|].
  exact (two_keeps wf one bounds c fac (strat_bottom_typed E 0 [])).
Qed.

Theorem two_no_failure_classifier d : closed d ->
  ~ answers Scott.code (fun p => loses E R (instance p)) d.
Proof.
  refine (@no_extensional_decider _ _ d).
  intros p cp. exact (proj1 (proj2 (proj2 (two_index cp)))).
Qed.

Theorem two_no_safety_classifier d : closed d ->
  ~ answers Scott.code (fun p => keeps E R strat_bottom (instance p)) d.
Proof.
  refine (@no_negative_classifier _ _ d).
  intros p cp. exact (proj2 (proj2 (proj2 (two_index cp)))).
Qed.

Theorem two_no_safety_recognizer d : closed d ->
  ~ recognizes (fun p => keeps E R strat_bottom (instance p)) d.
Proof.
  refine (@no_negative_recognizer _ _ d).
  intros p cp. exact (proj2 (proj2 (proj2 (two_index cp)))).
Qed.
End Index.

(** The old fixed endpoint stops witnessing a type error as soon as
    the third selector holds. This says nothing about preservation
    for arbitrary programs, or the absence of other bad endpoints. *)
Section Three.
Context {E:VEnv} (wf:VEnvWF E) (three:at_number E 3).
Let one := @downward E 3 1 wf ltac:(lia) three.

Lemma third_stuck U G P :
  VCtxWF E U G -> VHasType E U G P prop -> VHasType E U G stuck P.
Proof.
  intros wg p. pose proof (prop_self wf three wg) as self.
  exact (prop_cast wf one wg self p (closed_application wf one wg self self self)).
Qed.

Theorem third_safe {pat R t} : Strategy.between E pat R -> closed t ->
  ~ loses E R (check_run t) /\
  forall P, VHasType E 0 [] P prop -> keeps E R P (check_run t).
Proof.
  intros bounds sc. split.
  - rewrite (failure_law wf one bounds sc).
    intros [_ bad]. exact (bad _ (@third_stuck 0 [] _ I (strat_bottom_typed E 0 []))).
  - intros P p. rewrite (safety_law wf one bounds sc p).
    intro h. exact (@third_stuck 0 [] _ I p).
Qed.
End Three.

Print Assumptions pull_sort_app.
Print Assumptions two_stuck.
Print Assumptions check_typed.
Print Assumptions failure_law.
Print Assumptions safety_law.
Print Assumptions two_loses.
Print Assumptions two_keeps.
Print Assumptions two_index.
Print Assumptions two_no_failure_classifier.
Print Assumptions two_no_safety_classifier.
Print Assumptions two_no_safety_recognizer.
Print Assumptions third_stuck.
Print Assumptions third_safe.
