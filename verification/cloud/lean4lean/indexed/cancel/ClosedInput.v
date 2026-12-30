(** The very same axiom used to discharge inverse weakening also
    produces a CLOSED major at which the public evaluator and the
    declarative observation disagree. No lambda is needed in the body. *)
From Cancel Require Export Resolution.
From LeanPort Require Import Checker Syntax Declarations EnvDeclTheory
  PatternConfluence InjectivityPreservation.
From Joint Require Import PrefixMatchRead PrefixMatchBridge PrefixMatchAlias
  MotiveDeclHistory.
From Joint Require Singleton.
From Reach Require Probe Read Focus Batch Gap Retract.
From FibreCheck Require Origin.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition term := EApp (EConst Omega.key [Probe.one]) Singleton.B.
Definition major := VApp (VConst Omega.key [Read.u1]) B.
Definition ty := Probe.at_major term.
Definition body := ESort Probe.one.
Definition req := InputOpaque NameAnon [] ty body false.
Definition row := entry opaque NameAnon [] ty body.
Definition output := row :: Reorder.base.
Definition item := VDOpaque (semantic NameAnon 0 (Read.observe major) (VSort Read.u1)).

Lemma run :
  infer 24 Reorder.base [] empty_context term = Accept Singleton.B /\
  whnf 24 Reorder.base [] empty_context ty = Accept (ESort Probe.two) /\
  check 24 Reorder.base [] empty_context body ty = Accept tt /\
  check_declarations 24 Reorder.base [req] = Accept output /\
  scan (firstn 1 output) = Some [item] /\ scan output = Some (item :: Reorder.trace).
Proof. repeat split; reflexivity. Qed.

Theorem universal U u X : vlevel_wf U u -> VHasType Reorder.T U [] X (VSort u) ->
  VHasType Reorder.T U [] (VApp (VConst Omega.key [u]) X) X.
Proof.
  intros wu tx.
  pose proof (proj1 Reorder.same U [] _ _ _
    (omega_at (venv_add_const_lookup_self _ _ _ Omega.add) wu)) as k.
  pose proof (@VHasType_app Reorder.T U [] _ X (VSort u) (VBVar 0) k tx) as h.
  change (vinst0 (VBVar 0) X) with (vliftN 0 0 X) in h. now rewrite vliftN_zero in h.
Qed.

Theorem major_typed : VHasType Reorder.T 0 [] major B.
Proof.
  apply (@universal 0 Read.u1 B I). apply (proj1 Reorder.same 0 [] B B (VSort Read.u1)).
  exact (VEnvOrdered_preserve_VIsDefEq (ac_ord Omega.add) (tb Focus.known [])).
Qed.

Theorem type_formed : VHasType Reorder.T 0 [] (Read.observe major) (VSort Read.u3).
Proof.
  pose proof (proj1 Reorder.same 0 [B] _ _ _
    (VEnvOrdered_preserve_VIsDefEq (ac_ord Omega.add)
      (Focus.observe_type Focus.variable))) as h.
  pose proof (VIsDefEq_instN (VEnvWF_closed (VEnvDeclsWF_to_VEnvWF Reorder.history))
    major_typed h (VCtxInstN_zero [] major B)) as t.
  exact t.
Qed.

Theorem different_inhabitant :
  (exists t, VHasType Reorder.T 0 [] t (Read.observe major)) /\
  VHasType Reorder.T 0 [] (VSort Read.u1) (VSort Read.u2).
Proof.
  split; [eexists; exact (@universal 0 Read.u3 _ I type_formed)|].
  exact (VHasType_sort Reorder.T 0 [] Read.u1 I).
Qed.

Lemma blocked i h : ~ Wh (VApp (VBVar i) B) h.
Proof.
  intro w. inversion w; subst;
    match goal with | l : Wh (VBVar _) _ |- _ => inversion l end.
Qed.

Theorem stuck U u : ~ VIsDefEqU Reorder.T U [] (Read.observe major) (VSort u).
Proof.
  intros [D e].
  destruct (abstract_eq Retract.wf Omega.validity Omega.add (U:=U) (G:=[]) I
    (proj2 Reorder.same U [] _ _ _ e)) as (d&vs&_&_&_&_&_&_&wh&h).
  pose (i := ac_idx d vs [Read.u1]).
  destruct (@observation U _ (VApp (VBVar i) B) u wh (ex_intro _ _ h)) as [p s].
  apply steps_tag in s. exact (blocked s).
Qed.

Theorem wrong : ~ VHasType Reorder.T 0 [] (VSort Read.u1) (Read.observe major).
Proof.
  intro t.
  destruct (@VIsDefEq_uniq_same Reorder.T 0 [] _ _ _ _ _
    (VEnvDeclsWF_to_VEnvWF Reorder.history) (safe (Reorder.cert filled_certificate)) I
    t (VHasType_sort Reorder.T 0 [] Read.u1 I)) as [u e].
  exact (stuck (ex_intro _ (VSort u) e)).
Qed.

Theorem failed : ~realizable output.
Proof.
  assert (p : scan Reorder.base = Some Reorder.trace) by reflexivity.
  assert (a : admit 24 Reorder.base req = Accept output) by reflexivity.
  assert (r : read_plain row = Some item) by reflexivity.
  intro h. exact (wrong (proj2 (Batch.extension p Reorder.history a r) h)).
Qed.

Theorem closed_example :
  Origin.reachable Reorder.base /\ certified Reorder.base Reorder.trace Reorder.T /\
  VHasType Reorder.T 0 [] major B /\
  whnf 24 Reorder.base [] empty_context ty = Accept (ESort Probe.two) /\
  ~ VIsDefEqU Reorder.T 0 [] (Read.observe major) (VSort Read.u2) /\
  check_declarations 24 Reorder.base [req] = Accept output /\
  scan (firstn 1 output) = Some [item] /\ Origin.reachable output /\ ~realizable output.
Proof.
  destruct run as (_&w&_&a&s&_).
  exact (conj Reorder.loaded (conj (Reorder.cert filled_certificate)
    (conj major_typed (conj w (conj (@stuck 0 Read.u2) (conj a (conj s
      (conj (Origin.ordinary Reorder.loaded a) failed)))))))).
Qed.

Print Assumptions run.
Print Assumptions universal.
Print Assumptions major_typed.
Print Assumptions type_formed.
Print Assumptions different_inhabitant.
Print Assumptions blocked.
Print Assumptions stuck.
Print Assumptions wrong.
Print Assumptions failed.
Print Assumptions closed_example.
