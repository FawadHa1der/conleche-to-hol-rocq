(* SPDX-License-Identifier: Apache-2.0
   Persistent and cached admission share an invariant. The engine and fuel
   may change after any request. Failed requests can be arbitrarily outside
   the supported fragment because the transaction API rolls them back. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker PersistentIndex PersistentAdmission
  FuelConfig CachedChecker SemanticModel DeclarativeTyping PatternConfluence
  VerifyExpr VerifyEnvironment VerifyCachedChecker.
Import ListNotations.

Set Implicit Arguments.
Unset Strict Implicit.

Record Checkpoint (s : runtime_state) (E : VEnv) : Prop := {
  cp_pure : PureConstEnv (state_environment s);
  cp_sound : VEnvSound (state_environment s) E;
  cp_names : VEnvNamesAligned (state_environment s) E
}.

Lemma initial_checkpoint :
  DefEqInjectivity venv_empty -> Checkpoint initial_state venv_empty.
Proof.
  intro boot. constructor; [exact PureConstEnv_empty|exact (VEnvSound_empty boot)|
     exact VEnvNamesAligned_empty].
Qed.

Inductive Engine : Type :=
| Persistent (fuel : nat)
| Cached (cfg : fuel_config).

Definition submit (eng : Engine) (s : runtime_state) (req : admission_batch) :=
  match eng with
  | Persistent fuel => state_step fuel s req
  | Cached cfg => admit_batch_cached cfg s req
  end.

Definition run_transaction (eng : Engine) (s : runtime_state) (req : admission_batch) :=
  match eng with
  | Persistent fuel => runtime_transaction fuel s req
  | Cached cfg => cached_transaction cfg s req
  end.

Definition run_stream (eng : Engine) (s : runtime_state) (rs : list admission_batch) :=
  match eng with
  | Persistent fuel => state_stream fuel s rs
  | Cached cfg => cached_stream cfg s rs
  end.

Theorem stream_checkpoint eng rs s t E :
  Checkpoint s E -> Forall unified_request rs -> run_stream eng s rs = Accept t ->
  exists F, venv_ordered E F /\ Checkpoint t F.
Proof.
  intros [pure sound names] all h. destruct eng as [fuel|cfg].
  - pose proof (state_stream_refines fuel rs s) as ref.
    cbn [run_stream] in h. rewrite h in ref.
    destruct (@reference_stream_unified_sound fuel rs all (state_environment s) E
      (state_environment t) pure sound names (eq_sym ref))
      as (F & p & ord & _ & sf & nf).
    exists F. split; [exact ord|constructor; assumption].
  - destruct (@cached_stream_unified_sound cfg rs all s t E pure sound names h)
      as (F & p & ord & _ & nf & sf).
    exists F. split; [exact ord|constructor; assumption].
Qed.

Theorem submit_checkpoint eng req s t E :
  Checkpoint s E -> unified_request req -> submit eng s req = Accept t ->
  exists F, venv_ordered E F /\ Checkpoint t F.
Proof.
  intros cp ok h. eapply (stream_checkpoint (eng:=eng) (rs:=[req]) cp).
  - constructor; [assumption|constructor].
  - destruct eng; cbn [submit] in h;
      cbn [run_stream state_stream cached_stream]; rewrite h; reflexivity.
Qed.

Lemma transaction_cases eng req s t r :
  run_transaction eng s req = (t,r) ->
  (r = Accept tt /\ submit eng s req = Accept t) \/
  (r <> Accept tt /\ t = s).
Proof.
  intro h.
  assert (view : match submit eng s req with
    | Accept t' => (t', Accept tt)
    | Reject why => (s, Reject why)
    | Decline why => (s, Decline why)
    end = (t,r)) by (destruct eng; exact h).
  destruct (submit eng s req); inversion view; subst; auto; right; split; congruence.
Qed.

Theorem transaction_checkpoint eng req s t E r :
  Checkpoint s E ->
  run_transaction eng s req = (t,r) ->
  (r = Accept tt -> unified_request req) ->
  exists F, venv_ordered E F /\ Checkpoint t F /\
    (r <> Accept tt -> t = s /\ F = E).
Proof.
  intros cp h ok. destruct (transaction_cases h) as [[accept ha]|[no ->]].
  - destruct (submit_checkpoint cp (ok accept) ha) as (F & ord & next).
    exists F. split; [assumption|]. split; [assumption|]. contradiction.
  - exists E. split; [apply venv_ordered_refl|]. split; auto.
Qed.

Record Event := {
  engine : Engine;
  request : admission_batch;
  answer : result unit
}.

Definition supported (e : Event) :=
  answer e = Accept tt -> unified_request (request e).

(* The trace is data, not an existential acceptance assumption. Each entry
   records the actual result, including the precise reason for a failure. *)
Inductive Runs : runtime_state -> list Event -> runtime_state -> Prop :=
| runs_nil : forall s, Runs s [] s
| runs_cons : forall s e t es u,
    run_transaction (engine e) s (request e) = (t,answer e) ->
    Runs t es u -> Runs s (e :: es) u.

Inductive Certified : runtime_state -> VEnv -> list Event -> runtime_state -> VEnv -> Prop :=
| cert_nil : forall s E, Checkpoint s E -> Certified s E [] s E
| cert_cons : forall s E e t F es u H,
    Checkpoint s E ->
    run_transaction (engine e) s (request e) = (t,answer e) ->
    venv_ordered E F ->
    (answer e <> Accept tt -> t = s /\ F = E) ->
    Certified t F es u H -> Certified s E (e :: es) u H.

Theorem certify s E es u : Checkpoint s E -> Forall supported es ->
  Runs s es u -> exists H, Certified s E es u H.
Proof.
  intros cp all runs. revert E cp all. induction runs; intros E cp all.
  - exists E. constructor. exact cp.
  - inversion all as [|? ? ok rest]; subst.
    destruct (transaction_checkpoint cp H ok) as (F & ord & next & rollback).
    destruct (IHruns F next rest) as (G & cert).
    exists G. econstructor; eassumption.
Qed.

Theorem certified_endpoint s E es t F :
  Certified s E es t F -> venv_ordered E F /\ Checkpoint t F.
Proof.
  induction 1.
  - split; [apply venv_ordered_refl|assumption].
  - destruct IHCertified as [ord cp]. split; [eapply venv_ordered_trans; eassumption|exact cp].
Qed.

(* A stream that accepts every batch is a special case of a journal. *)
Definition accepted (eng : Engine) (req : admission_batch) : Event :=
  {| engine := eng; request := req; answer := Accept tt |}.

Theorem journal_stream eng s rs t :
  run_stream eng s rs = Accept t <-> Runs s (map (accepted eng) rs) t.
Proof.
  revert s t. induction rs as [|req rs IH]; intros s t.
  - destruct eng; split; intro h; inversion h; subst; constructor.
  - change (run_stream eng s (req :: rs) = Accept t <->
        Runs s (accepted eng req :: map (accepted eng) rs) t).
    assert (unroll : run_stream eng s (req :: rs) =
      bind (submit eng s req) (fun s' => run_stream eng s' rs))
      by (destruct eng; reflexivity).
    rewrite unroll. split.
    + destruct (submit eng s req) as [s'| |] eqn:h; cbn [bind]; try discriminate.
      intro ok. eapply runs_cons with (t:=s').
      * cbn [accepted engine request answer]. destruct eng;
          cbn [submit] in h;
          unfold run_transaction, runtime_transaction, transaction, cached_transaction;
          rewrite h; reflexivity.
      * now apply IH.
    + intro runs. inversion runs as [|? ? s' ? ? h tail]; subst.
      cbn [accepted engine request answer] in h.
      destruct (transaction_cases h) as [[_ a]|[no _]]; [|contradiction].
      rewrite a. apply IH. assumption.
Qed.

Print Assumptions initial_checkpoint.
Print Assumptions stream_checkpoint.
Print Assumptions submit_checkpoint.
Print Assumptions transaction_checkpoint.
Print Assumptions certify.
Print Assumptions certified_endpoint.
Print Assumptions journal_stream.
