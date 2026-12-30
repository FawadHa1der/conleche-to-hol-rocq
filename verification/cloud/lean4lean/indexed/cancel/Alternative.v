(** Three successful calls from empty. A polymorphic object-language
    axiom fills every domain. Still, every use of its finitely many
    instances can be abstracted over, preserving the earlier separation
    of the submitted body and its proposed type in open contexts. *)
From Cancel Require Export Omega.
From Stdlib Require Import NArith.
From LeanPort Require Import Syntax Checker Declarations EnvDeclTheory
  PatternConfluence InjectivityPreservation.
From Joint Require Import PrefixMatchRead PrefixMatchAlias PrefixMatch
  PrefixMatchBridge MotiveDeclHistory CallReader.
From Grove Require SelectorLocal SelectorReplay.
From FibreCheck Require Origin.
From Reach Require Probe Read Retract Batch Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition univ := NameNum NameAnon 72%N.
Definition ty := EPi NameAnon BDefault (ESort (LParam univ)) (EBVar 0).
Definition request := InputAxiom key [univ] ty false.
Definition row := entry assumption key [univ] ty ty.
Definition base := row::Probe.base.
Definition trace := ax::Read.trace.
Definition bad := entry opaque NameAnon [] Probe.target1 Probe.value1.
Definition output := bad::base.

Lemma axiom_run : check_declarations 12 Probe.base [request] = Accept base.
Proof. reflexivity. Qed.

Lemma axiom_read : scan base = Some trace.
Proof. reflexivity. Qed.

Lemma reachable : Origin.reachable base.
Proof. exact (Origin.ordinary Probe.reachable_base axiom_run). Qed.

Lemma bad_run : admit 12 base Probe.request = Accept output.
Proof. reflexivity. Qed.

Lemma bad_read : read_plain bad = Some Read.fresh /\
  scan (firstn 1 output) = Some [Read.fresh] /\
  scan output = Some (Read.fresh :: trace).
Proof. repeat split; reflexivity. Qed.

Lemma bad_accepted : check_declarations 12 base [Probe.request] = Accept output.
Proof. exact (proj2 (Batch.singleton bad_run)). Qed.

Lemma impossible U : ~ VHasType E U [] Read.value Read.target.
Proof.
  intro h.
  destruct (@ac_forward_exists model key sig E Retract.wf validity add U [] _ _ _ h)
    as (edges&ok&_&_&_&translate).
  pose proof (ac_verts_valid_endpoints ok) as verts.
  pose proof (translate edges (edge_endpoints edges) (incl_refl _) ok verts
    (fun a b p => edge_endpoints_in p)) as tx.
  exact (value_stuck (@ac_cbot_wf model sig Retract.wf validity U _ verts) tx).
Qed.

Theorem failed : ~realizable output.
Proof.
  intro h. exact (@impossible 0 (proj2 (Batch.extension axiom_read Omega.history
    bad_run (proj1 bad_read)) h)).
Qed.

Theorem concrete : Origin.reachable base /\ scan base = Some trace /\ VEnvDeclsWF trace E /\
  check_declarations 12 base [Probe.request] = Accept output /\
  scan (firstn 1 output) = Some [Read.fresh] /\ Origin.reachable output /\
  scan output = Some (Read.fresh :: trace) /\
  (exists e, rebuild output = Some e /\ corresponds output e) /\
  ~SelectorLocal.obligation E Read.fresh /\ ~realizable output /\ ~certifiable output.
Proof.
  destruct bad_read as (_&p&q).
  exact (conj reachable (conj axiom_read (conj Omega.history (conj bad_accepted
    (conj p (conj (Origin.ordinary reachable bad_accepted) (conj q (conj
      (SelectorReplay.structural (proj1 (from_history axiom_read Omega.history)) bad_accepted q)
      (conj (@impossible 0) (conj failed (fun h => failed (realize h)))))))))))).
Qed.

Theorem conditional : DefEqInjectivity E -> ~Gap.preserves.
Proof.
  intros inj law. pose proof (Build_certified axiom_read Omega.history inj) as st.
  exact (failed (law _ _ _ _ _ _ _ reachable st bad_accepted (proj1 (proj2 bad_read)))).
Qed.

Print Assumptions axiom_run.
Print Assumptions axiom_read.
Print Assumptions reachable.
Print Assumptions bad_run.
Print Assumptions bad_read.
Print Assumptions bad_accepted.
Print Assumptions impossible.
Print Assumptions failed.
Print Assumptions concrete.
Print Assumptions conditional.
