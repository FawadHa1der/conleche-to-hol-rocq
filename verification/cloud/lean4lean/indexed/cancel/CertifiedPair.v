(** Two executions from the SAME certified prefix. The public checker
    accepts either body, installation forgets the body, and the resulting
    semantic environment is injective. The two histories nevertheless
    have opposite answers to both certification and realizability. *)
From Cancel Require Export Public Resolution.
From LeanPort Require Import Syntax Checker Declarations EnvDeclTheory
  PatternConfluence InjectivityPreservation.
From Joint Require Import PrefixMatchRead PrefixMatchAlias MotiveDeclHistory
  CallReader PrefixMatchReplay PrefixMatch PrefixMatchBridge.
From Grove Require SelectorGate.
From FibreCheck Require Origin.
From Reach Require Probe Read Batch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition output := Public.row :: Reorder.base.

Lemma repair_run : admit 12 Reorder.base Public.request = Accept output.
Proof. reflexivity. Qed.

Lemma accepted : check_declarations 12 Reorder.base [Public.request] = Accept output.
Proof. exact (proj2 (Batch.singleton repair_run)). Qed.

Lemma repaired_body : VHasType Reorder.T 0 [] repaired Read.target.
Proof.
  pose proof (VIsDefEq_refl_l (proj2 (proj2 (@submitted_repair 0 [] I)))) as h.
  exact (proj1 Reorder.same 0 [] repaired repaired Read.target
    (VEnvOrdered_preserve_VIsDefEq (ac_ord Omega.add) h)).
Qed.

Theorem valid : realizable output.
Proof.
  assert (p : scan Reorder.base = Some Reorder.trace) by reflexivity.
  exact (proj1 (Batch.extension p Reorder.history repair_run (proj2 Public.repair_read))
    repaired_body).
Qed.

Lemma same_rebuild : rebuild Reorder.output = rebuild output.
Proof. reflexivity. Qed.

Lemma good : certifiable output.
Proof.
  exact (proj2 (proj1 (SelectorGate.batch (Reorder.cert filled_certificate) accepted)) valid).
Qed.

Theorem shared :
  exists E, rebuild Reorder.output = Some E /\ rebuild output = Some E /\
    corresponds Reorder.output E /\ corresponds output E /\ DefEqInjectivity E.
Proof.
  destruct good as (ts&E&st).
  destruct (PrefixMatchBridge.recover st) as (r&c&_).
  pose proof (eq_trans same_rebuild r) as s.
  exists E. exact (conj s (conj r (conj (rebuild_exact s) (conj c (safe st))))).
Qed.

Theorem pair :
  Origin.reachable Reorder.base /\ certified Reorder.base Reorder.trace Reorder.T /\
  check_declarations 12 Reorder.base [Probe.request] = Accept Reorder.output /\
  check_declarations 12 Reorder.base [Public.request] = Accept output /\
  Origin.reachable Reorder.output /\ Origin.reachable output /\
  ~realizable Reorder.output /\ realizable output /\
  ~certifiable Reorder.output /\ certifiable output /\
  exists E, rebuild Reorder.output = Some E /\ rebuild output = Some E /\
    corresponds Reorder.output E /\ corresponds output E /\ DefEqInjectivity E.
Proof.
  exact (conj Reorder.loaded (conj (Reorder.cert filled_certificate) (conj Reorder.last_run
    (conj accepted (conj (Origin.ordinary Reorder.loaded Reorder.last_run)
      (conj (Origin.ordinary Reorder.loaded accepted) (conj Reorder.failed
        (conj valid (conj (fun h => Reorder.failed (realize h)) (conj good shared)))))))))).
Qed.

(** Even supplying the entire starting table, the same proposed opaque
    name and type, and the fuel budget cannot help a test that sees only
    the reconstructed environment of the result. *)
Definition classifies (P : environment -> Prop) :=
  exists test : nat -> environment -> name -> list name -> expr -> VEnv -> Prop,
    forall f env tr A n us ty x out E,
      Origin.reachable env -> certified env tr A ->
      check_declarations f env [InputOpaque n us ty x false] = Accept out ->
      rebuild out = Some E -> DefEqInjectivity E ->
      (test f env n us ty E <-> P out).

Lemma separation P : ~P Reorder.output -> P output -> ~classifies P.
Proof.
  intros no yes (test&law).
  destruct shared as (E&bad&ok&_&_&i).
  pose proof (law 12 _ _ _ NameAnon [] Probe.target1 Probe.value1 _ _
    Reorder.loaded (Reorder.cert filled_certificate) Reorder.last_run bad i) as l.
  pose proof (law 12 _ _ _ NameAnon [] Probe.target1 Public.surface_repair _ _
    Reorder.loaded (Reorder.cert filled_certificate) accepted ok i) as r.
  exact (no (proj1 l (proj2 r yes))).
Qed.

Theorem no_test : ~classifies realizable /\ ~classifies certifiable.
Proof.
  split; apply separation; [exact Reorder.failed|exact valid| |exact good].
  exact (fun h => Reorder.failed (realize h)).
Qed.

Print Assumptions repair_run.
Print Assumptions accepted.
Print Assumptions repaired_body.
Print Assumptions valid.
Print Assumptions same_rebuild.
Print Assumptions good.
Print Assumptions shared.
Print Assumptions pair.
Print Assumptions separation.
Print Assumptions no_test.
