(* SPDX-License-Identifier: Apache-2.0
   Entry points without a semantic bootstrap hypothesis.

   The request restrictions are precisely LeanPort's predicates. A unified
   stream may contain DAG, ordinary and mutual batches and inductive batches
   whose inductive_input_unsafe flag is true. It excludes quotient batches
   and safe inductive batches. The journal theorems require this condition
   only on successful admissions. Term checks below use Checker.v in the
   resulting environment. Neither equivalence of the engines nor success on
   all well-typed inputs is required. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes Checker PersistentIndex
  PersistentAdmission FuelConfig CachedChecker SemanticModel DeclarativeTyping
  PatternConfluence VerifyExpr VerifyTypeChecker VerifyEnvironment VerifyCachedChecker.
From Joint Require Import CheckerGuarantee CheckerRead CheckerTransactions Injectivity.
Import ListNotations.

Set Implicit Arguments.
Unset Strict Implicit.

Theorem initial_sound : VEnvSound [] venv_empty.
Proof. exact (VEnvSound_empty empty_injectivity). Qed.

Theorem initial_methods fuel ps mode :
  FullMethodsSound [] venv_empty ps true (checker_mode mode fuel [] ps).
Proof. exact (checker_mode_sound fuel ps initial_sound mode). Qed.

Theorem persistent_unified fuel rs t :
  Forall unified_request rs ->
  state_stream fuel initial_state rs = Accept t ->
  exists E, VEnvWF E /\ VEnvSound (state_environment t) E.
Proof. exact (@state_stream_unified_from_initial_sound fuel rs t empty_injectivity). Qed.

Theorem persistent_pure fuel rs t :
  Forall pure_request rs ->
  state_stream fuel initial_state rs = Accept t ->
  exists E, VEnvWF E /\ VEnvSound (state_environment t) E.
Proof. exact (@state_stream_from_initial_sound fuel rs t empty_injectivity). Qed.

Theorem cached_unified cfg rs t :
  Forall unified_request rs ->
  cached_stream cfg initial_state rs = Accept t ->
  exists E, VEnvWF E /\ VEnvSound (state_environment t) E.
Proof. exact (@cached_stream_unified_from_initial_sound cfg rs t empty_injectivity). Qed.

Theorem cached_pure cfg rs t :
  Forall pure_request rs ->
  cached_stream cfg initial_state rs = Accept t ->
  exists E, VEnvWF E /\ VEnvSound (state_environment t) E.
Proof. exact (@cached_stream_from_initial_sound cfg rs t empty_injectivity). Qed.

Record Ready (t : runtime_state) (E : VEnv) : Prop := {
  ready_checkpoint : Checkpoint t E;
  ready_injective : DefEqInjectivity E;
  ready_read : ReadGuarantee (state_environment t) E;
  ready_methods : forall fuel ps mode,
    FullMethodsSound (state_environment t) E ps true
      (checker_mode mode fuel (state_environment t) ps)
}.

Theorem checkpoint_ready t E : Checkpoint t E -> Ready t E.
Proof.
  intro cp. pose proof (cp_sound cp) as sound. constructor.
  - exact cp.
  - exact (ves_inj sound).
  - exact (read_guarantee (cp_pure cp) sound).
  - intros. apply checker_mode_sound. exact sound.
Qed.

Theorem journal_ready es t :
  Forall supported es -> Runs initial_state es t ->
  exists E, Certified initial_state venv_empty es t E /\ Ready t E.
Proof.
  intros ok runs.
  destruct (certify (initial_checkpoint empty_injectivity) ok runs) as [E cert].
  exists E. split; [exact cert|].
  exact (checkpoint_ready (proj2 (certified_endpoint cert))).
Qed.

Theorem stream_ready eng rs t :
  Forall unified_request rs -> run_stream eng initial_state rs = Accept t ->
  exists E, Ready t E.
Proof.
  intros ok run.
  destruct (stream_checkpoint (initial_checkpoint empty_injectivity) ok run)
    as (E & _ & cp).
  exists E. exact (checkpoint_ready cp).
Qed.

(* Every closed check at every reachable checkpoint has a canonical
   translation. A single E works uniformly for all subsequent check calls.
   The witnesses also work in every ordered semantic extension of E. *)
Theorem journal_checks es t :
  Forall supported es -> Runs initial_state es t ->
  exists E, Ready t E /\
    forall ps fuel e ty,
      check fuel (state_environment t) ps empty_context e ty = Accept tt ->
      exists x y u, read_term ps vl_empty e = Some x /\
                    read_term ps vl_empty ty = Some y /\
        forall F, venv_ordered E F ->
          VHasType F (length ps) [] y (VSort u) /\
          VHasType F (length ps) [] x y.
Proof.
  intros ok runs. destruct (journal_ready ok runs) as (E & _ & ready).
  exists E. split; [exact ready|]. intros ps fuel e ty h.
  pose proof (cp_sound (ready_checkpoint ready)) as sound.
  pose proof (VTrExpr_empty_ctx_wf (state_environment t) ps (ves_wf sound)) as ctx.
  destruct (read_check (ready_read ready) ctx h) as (x & y & u & good).
  destruct (good E (venv_ordered_refl E)) as ([a _] & [b _] & _).
  exists x, y, u. split; [exact a|]. split; [exact b|].
  intros F ord. exact (proj2 (proj2 (good F ord))).
Qed.

Theorem stream_sort_eval eng rs t ps fuel u v :
  Forall unified_request rs -> run_stream eng initial_state rs = Accept t ->
  check_defeq fuel (state_environment t) ps empty_context (ESort u) (ESort v) = Accept tt ->
  forall rho, level_eval rho u = level_eval rho v.
Proof.
  intros ok run h. destruct (stream_ready ok run) as [E r].
  pose proof (cp_sound (ready_checkpoint r)) as sound.
  exact (literal_sort_eval sound
    (VTrExpr_empty_ctx_wf (state_environment t) ps (ves_wf sound)) h).
Qed.

Theorem stream_sort_pi eng rs t ps fuel l n i A B :
  Forall unified_request rs -> run_stream eng initial_state rs = Accept t ->
  check_defeq fuel (state_environment t) ps empty_context
    (ESort l) (EPi n i A B) <> Accept tt /\
  check_defeq fuel (state_environment t) ps empty_context
    (EPi n i A B) (ESort l) <> Accept tt.
Proof.
  intros ok run. destruct (stream_ready ok run) as [E r].
  pose proof (cp_sound (ready_checkpoint r)) as sound.
  pose proof (VTrExpr_empty_ctx_wf (state_environment t) ps (ves_wf sound)) as ctx.
  split; intro h.
  - exact (literal_sort_pi sound ctx h).
  - exact (literal_pi_sort sound ctx h).
Qed.

Theorem stream_pi_cancel eng rs t :
  Forall unified_request rs -> run_stream eng initial_state rs = Accept t ->
  exists E, Ready t E /\
    forall ps fuel n i A B m j C D,
      check_defeq fuel (state_environment t) ps empty_context
        (EPi n i A B) (EPi m j C D) = Accept tt ->
      exists a b c d u v,
        read_term ps vl_empty A = Some a /\
        read_term ps (vl_push_lam vl_empty a) B = Some b /\
        read_term ps vl_empty C = Some c /\
        read_term ps (vl_push_lam vl_empty c) D = Some d /\
        VIsDefEq E (length ps) [] a c (VSort u) /\
        VIsDefEq E (length ps) [a] b d (VSort v).
Proof.
  intros ok run. destruct (stream_ready ok run) as [E r].
  exists E. split; [exact r|]. intros ps fuel n i A B m j C D h.
  pose proof (cp_sound (ready_checkpoint r)) as sound.
  pose proof (cp_pure (ready_checkpoint r)) as pure.
  pose proof (VTrExpr_empty_ctx_wf (state_environment t) ps (ves_wf sound)) as ctx.
  destruct (literal_pi_pi sound ctx h)
    as (a & b & c & d & u & v & ra & rb & rc & rd & ac & bd).
  exists a, b, c, d, u, v.
  exact (conj (proj1 (pure_read pure ra)) (conj (proj1 (pure_read pure rb))
    (conj (proj1 (pure_read pure rc)) (conj (proj1 (pure_read pure rd))
      (conj ac bd))))).
Qed.

Print Assumptions initial_sound.
Print Assumptions initial_methods.
Print Assumptions persistent_unified.
Print Assumptions persistent_pure.
Print Assumptions cached_unified.
Print Assumptions cached_pure.
Print Assumptions checkpoint_ready.
Print Assumptions journal_ready.
Print Assumptions stream_ready.
Print Assumptions journal_checks.
Print Assumptions stream_sort_eval.
Print Assumptions stream_sort_pi.
Print Assumptions stream_pi_cancel.
