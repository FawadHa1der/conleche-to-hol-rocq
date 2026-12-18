(** Total synthesis with geometric fuel growth. The first attempt is
    made at depth 8 to allow ordinary examples to reduce in the VM.
    Exhausting that attempt invokes an unbounded constructive search
    justified by the convergence theorem. *)
From Joint Require Export StratInfer.
From Joint Require Import StrengthDecSearch EquationsFast.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma inferRun_terminates ds U G x :
  exists k, has_answer (fun i => inferRun ds (FastInference.budget (4+i)) U G x) k.
Proof.
  destruct (inferRun_complete ds U G x) as [o [k [_ run]]]. exists k.
  unfold has_answer. rewrite run by (pose proof (FastInference.budget_growth (4+k)); lia).
  exact I.
Qed.

Definition inferTotal ds U G x :=
  match inferRun ds 8 U G x with
  | Some o => o
  | None => proj1_sig (search_answer
      (r := fun i => inferRun ds (FastInference.budget (4+i)) U G x)
      (inferRun_terminates ds U G x))
  end.

Theorem inferTotal_witness ds U G x :
  exists n, inferRun ds n U G x = Some (inferTotal ds U G x).
Proof.
  unfold inferTotal. destruct (inferRun ds 8 U G x) as [o|] eqn:test.
  - exists 8. exact test.
  - destruct (search_answer (r := fun i => inferRun ds (FastInference.budget (4+i)) U G x)
      (inferRun_terminates ds U G x)) as [o [j run]].
    exists (FastInference.budget (4+j)). exact run.
Qed.

Theorem inferTotal_exact ds U G x T :
  (exists A, inferTotal ds U G x = Some A /\ ValidRequest ds U G (Convert A T)) <->
  ValidRequest ds U G (CheckAt x T).
Proof.
  destruct (inferTotal_witness ds U G x) as [n run]. exact (inferRun_exact run T).
Qed.

Theorem inferTotal_sound {ds U G x A} :
  inferTotal ds U G x = Some A -> ValidRequest ds U G (CheckAt x A).
Proof.
  intro answer. destruct (inferTotal_witness ds U G x) as [n run].
  rewrite answer in run. exact (inferRun_result run).
Qed.

Theorem inferTotal_reject ds U G x :
  inferTotal ds U G x = None <-> ~ ValidRequest ds U G (CheckTerm x).
Proof.
  destruct (inferTotal_witness ds U G x) as [n run]. exact (inferRun_reject run).
Qed.

Definition inferCertified ds U G x :
  { A : VExpr | ValidRequest ds U G (CheckAt x A) /\
    forall T, ValidRequest ds U G (Convert A T) <-> ValidRequest ds U G (CheckAt x T) }
  + {~ ValidRequest ds U G (CheckTerm x)}.
Proof.
  destruct (inferTotal ds U G x) as [A|] eqn:answer.
  - left. exists A. split; [exact (inferTotal_sound answer)|].
    intro T. rewrite <- inferTotal_exact. split.
    + intro h. exists A. auto.
    + intros [B [run valid]]. rewrite answer in run. now injection run as <-.
  - right. exact (proj1 (inferTotal_reject ds U G x) answer).
Defined.

Print Assumptions inferTotal_witness.
Print Assumptions inferTotal_exact.
Print Assumptions inferTotal_sound.
Print Assumptions inferTotal_reject.
Print Assumptions inferCertified.
