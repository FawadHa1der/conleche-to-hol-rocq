(** Optimal deterministic adaptive recognition of the imax-free
    fragment from numerical evaluations at successor depth zero. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

From Joint Require Import HiddenWitness HiddenUpper HiddenLower HiddenHeight.

Theorem necessary U n (t:machine n) : 2 <= U -> solves U t -> U < n.
Proof.
  intros two ok.
  exact (@HiddenLower.lower U n t (full U) (omit U) (mask U) two ok
    (@full_spec U two) (fun i => @omit_spec U i two) (fun i => @mask_spec U i two)
    (fun i xs => @full_agree U i xs two) (fun i j xs => @omit_agree U i j xs two)).
Qed.

Definition optimum U := if U <=? 1 then 0 else S U.

Theorem exact U :
  (exists t:machine (optimum U), bounded t /\ solves U t) /\
  (forall n (t:machine n), solves U t -> optimum U <= n).
Proof.
  unfold optimum. destruct (Nat.leb_spec U 1).
  - split;[exists (stop true);exact (conj I (trivial H))|intros;lia].
  - split.
    + exists (probe U []). exact (conj (small U (Forall_nil _)) (@HiddenUpper.upper U)).
    + intros n t ok. exact (@necessary U n t ltac:(lia) ok).
Qed.

Theorem meaning U n (t:machine n) : solves U t ->
  forall v, vlevel_wf U v -> depth v = 0 ->
  (run t v = true <-> exists w, vlevel_wf U w /\ simple w = true /\ vlevel_equiv v w).
Proof. intros ok v wf dep. rewrite (ok v wf dep). exact (eliminate wf). Qed.

Print Assumptions necessary.
Print Assumptions exact.
Print Assumptions meaning.
