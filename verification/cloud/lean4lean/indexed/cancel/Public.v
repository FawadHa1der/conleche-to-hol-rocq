(** Run the transformation through the public declaration API. Both
    calls start at the same reachable table with the same budget,
    name, declaration kind and proposed type. Only the body changes. *)
From Cancel Require Export Repair.
From LeanPort Require Import Syntax Checker Declarations EnvDeclTheory PatternConfluence.
From Joint Require Import PrefixMatchRead PrefixMatchAlias MotiveDeclHistory CallReader.
From Joint Require Import PrefixMatchReplay PrefixMatch PrefixMatchBridge.
From Grove Require SelectorGate SelectorLocal SelectorReplay.
From Joint Require Singleton.
From FibreCheck Require Origin.
From Reach Require Probe Read Batch Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition surface_family := ELam NameAnon BDefault Singleton.B (Probe.at_major (EBVar 0)).
Definition surface_branch := ELam NameAnon BDefault Singleton.prop
  (EApp Probe.value1 (EApp Singleton.C (EBVar 0))).
Definition surface_repair :=
  EApp (EApp (EConst F [Probe.three]) surface_family) surface_branch.
Definition request := InputOpaque NameAnon [] Probe.target1 surface_repair false.
Definition row := entry opaque NameAnon [] Probe.target1 surface_repair.
Definition output := row :: Probe.base.
Definition decoded := VDOpaque (semantic NameAnon 0 Read.target repaired).

Theorem repair_read :
  read [] 0 surface_repair = Some repaired /\ read_plain row = Some decoded.
Proof. split; reflexivity. Qed.

Theorem repair_run : admit 12 Probe.base request = Accept output.
Proof. reflexivity. Qed.

Theorem repair_history :
  check_declarations 12 Probe.base [request] = Accept output /\
  Origin.reachable output /\ scan output = Some (decoded::Read.trace) /\ realizable output.
Proof.
  destruct (Batch.singleton repair_run) as [width run].
  split; [exact run|]. split; [exact (Origin.ordinary Probe.reachable_base run)|].
  split.
  - unfold output. cbn [scan]. now rewrite width,(proj2 repair_read),(proj1 Read.base_read).
  - apply (proj1 (Batch.extension (proj1 Read.base_read) Positive.history
      repair_run (proj2 repair_read))).
    exact (VIsDefEq_refl_l (proj2 (proj2 (@submitted_repair 0 [] I)))).
Qed.

Theorem same_header :
  check_declarations 12 Probe.base [Probe.request] = Accept Probe.output /\
  check_declarations 12 Probe.base [request] = Accept output /\
  ~ realizable Probe.output /\ realizable output.
Proof.
  exact (conj Probe.accepted (conj (proj1 repair_history)
    (conj Gap.failed (proj2 (proj2 (proj2 repair_history)))))).
Qed.

Print Assumptions repair_read.
Print Assumptions repair_run.
Print Assumptions repair_history.
Print Assumptions same_header.

(** The scanner retains the body. Installation of an opaque declaration
    retains its signature and adds no body equation. The same semantic
    environment can therefore arise from inequivalent histories. *)
Lemma opaque_replay d k n T x y :
  install d (VDOpaque (semantic k n T x)) = install d (VDOpaque (semantic k n T y)).
Proof. reflexivity. Qed.

Theorem same_rebuild : rebuild Probe.output = rebuild output.
Proof.
  unfold rebuild.
  rewrite (proj2 (proj2 (proj2 Read.decoded))), (proj1 (proj2 (proj2 repair_history))).
  reflexivity.
Qed.

Theorem one_environment :
  exists E, rebuild Probe.output = Some E /\ rebuild output = Some E /\
    corresponds Probe.output E /\ corresponds output E /\
    ~ realizable Probe.output /\ realizable output.
Proof.
  pose proof (proj2 (proj2 (proj2 repair_history))) as ok.
  destruct ok as (ts&E&p&h).
  destruct (from_history p h) as [r c].
  pose proof (eq_trans same_rebuild r) as bad.
  exists E. exact (conj bad (conj r (conj (rebuild_exact bad)
    (conj c (conj Gap.failed (ex_intro _ ts (ex_intro _ E (conj p h)))))))).
Qed.

Theorem no_environment_test :
  ~ exists test : VEnv -> Prop, forall f env req out E,
    Origin.reachable env -> realizable env ->
    check_declarations f env [req] = Accept out ->
    rebuild out = Some E -> (test E <-> realizable out).
Proof.
  intros (test&law). destruct one_environment as (E&bad&good&_&_&no&yes).
  pose proof (proj1 (proj2 Read.base_read)) as old.
  apply no. apply (proj1 (law _ _ _ _ _ Probe.reachable_base old Probe.accepted bad)).
  exact (proj2 (law _ _ _ _ _ Probe.reachable_base old (proj1 repair_history) good) yes).
Qed.

Theorem conditional_certification : DefEqInjectivity model ->
  certifiable output /\ ~ certifiable Probe.output /\ ~ Gap.preserves.
Proof.
  intro h. destruct (proj2 Gap.exact_premise h) as (tr&E&st).
  split.
  - exact (proj2 (proj1 (SelectorGate.batch st (proj1 repair_history)))
      (proj2 (proj2 (proj2 repair_history)))).
  - exact (conj (fun bad => Gap.failed (realize bad)) (Gap.conditional h)).
Qed.

Print Assumptions opaque_replay.
Print Assumptions same_rebuild.
Print Assumptions one_environment.
Print Assumptions no_environment_test.
Print Assumptions conditional_certification.

(** Future replay can never separate the two histories when given the
    same further ordinary rows. No claim of equal checker behavior on
    the two inputs is used or needed here. *)
Lemma same_replay_prefix ds :
  replay (ds ++ Read.fresh :: Read.trace) = replay (ds ++ decoded :: Read.trace).
Proof.
  induction ds as [|d ds ih]; [reflexivity|].
  cbn [app replay] in *. now rewrite ih.
Qed.

Theorem future_rebuild ds : Forall (fun d => width d = plain) ds ->
  rebuild (ds ++ Probe.output) = rebuild (ds ++ output).
Proof.
  intro ws. unfold rebuild.
  rewrite (SelectorGate.split_scan (proj2 (proj2 (proj2 Read.decoded))) ws),
    (SelectorGate.split_scan (proj1 (proj2 (proj2 repair_history))) ws).
  destruct (scan ds) as [ts|]; [exact (same_replay_prefix ts)|reflexivity].
Qed.

Theorem future_failure ds : Forall (fun d => width d = plain) ds ->
  ~ realizable (ds ++ Probe.output).
Proof.
  intros ws (ts&E&p&h).
  destruct (@SelectorReplay.previous Probe.output ds ws ts p) as (tr&q&back).
  destruct (back E h) as [A hist]. apply Gap.failed. exists tr,A. now split.
Qed.

Theorem future_pair ds : Forall (fun d => width d = plain) ds ->
  realizable (ds ++ output) ->
  exists E, rebuild (ds ++ Probe.output) = Some E /\ rebuild (ds ++ output) = Some E /\
    corresponds (ds ++ Probe.output) E /\ corresponds (ds ++ output) E /\
    ~ realizable (ds ++ Probe.output) /\ realizable (ds ++ output).
Proof.
  intros ws (ts&E&p&h). destruct (from_history p h) as [r c].
  pose proof (eq_trans (future_rebuild ws) r) as bad.
  exists E. exact (conj bad (conj r (conj (rebuild_exact bad)
    (conj c (conj (future_failure ws) (ex_intro _ ts (ex_intro _ E (conj p h)))))))).
Qed.

Print Assumptions same_replay_prefix.
Print Assumptions future_rebuild.
Print Assumptions future_failure.
Print Assumptions future_pair.
