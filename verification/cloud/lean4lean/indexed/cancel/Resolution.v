(** A negative answer for the original universal statement. The axiom
    below is a submitted declaration, not an assumption of this proof.
    Axiom-first order exhibits certification at EVERY proper call prefix. *)
From Cancel Require Export Abstract Filled Reorder.
From Joint Require Import StratChain StratReduction PrefixMatchBridge
  MotiveDeclHistory PrefixMatchRead.
From LeanPort Require Import PatternConfluence InjectivityPreservation
  Syntax Checker Declarations Inductive EnvDeclTheory.
From Reach Require Retract Gap Probe Read Gate Batch.
From FibreCheck Require Origin.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma base_apart : SortedHeadDisjoint model.
Proof.
  intros U G u A B wg h.
  pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
  destruct (@observe_sorted W _ _ h) as [_ [back _]].
  destruct (back _ _ (wh_pi A B)) as [C [D [absurd _]]]. inversion absurd.
Qed.

Theorem filled_certificate : DefEqInjectivity Omega.E.
Proof.
  refine (@omega_injectivity Omega.E Omega.key Omega.wf
    (venv_add_const_lookup_self _ _ _ Omega.add) _ _ _).
  - exact (add_sorts Retract.wf Omega.validity Omega.add sorted_sorts).
  - exact (add_products Retract.wf Omega.validity Omega.add sorted_pi).
  - exact (add_apart Retract.wf Omega.validity Omega.add base_apart).
Qed.

Theorem base_certified : certified Alternative.base Alternative.trace Omega.E.
Proof. exact (Build_certified Alternative.axiom_read Omega.history filled_certificate). Qed.

Theorem all_prefixes :
  certified [] [] venv_empty /\
  check_declarations 12 [] [Alternative.request] = Accept [Alternative.row] /\
  certified [Alternative.row] [ax] Reorder.A /\
  admit_inductive 8 [Alternative.row] [Probe.family1] [Probe.ctor] [Probe.recd] =
    Accept Reorder.base /\
  Origin.reachable Reorder.base /\ certified Reorder.base Reorder.trace Reorder.T /\
  check_declarations 12 Reorder.base [Probe.request] = Accept Reorder.output /\
  scan (firstn 1 Reorder.output) = Some [Read.fresh] /\
  scan Reorder.output = Some (Read.fresh :: Reorder.trace) /\
  Origin.reachable Reorder.output /\ ~realizable Reorder.output /\ ~certifiable Reorder.output.
Proof. exact (Reorder.certified_path filled_certificate). Qed.

Theorem admission_fails : ~ Gap.preserves.
Proof.
  intro law.
  exact (Reorder.failed (law _ _ _ _ _ _ _ Reorder.loaded
    (Reorder.cert filled_certificate) Reorder.last_run eq_refl)).
Qed.

Theorem single_fails : ~ Batch.single.
Proof. intro law. exact (admission_fails (proj2 Batch.exact law)). Qed.

Theorem bodies_fail : ~Gate.bodies Reorder.base Reorder.T.
Proof.
  intro law. apply (@Alternative.impossible 0).
  apply (proj2 Reorder.same 0 [] Read.value Read.value Read.target).
  eapply (@law 12 [] Probe.target1 Read.target Probe.value1 Read.value); try reflexivity.
  split; [reflexivity|]. eexists. eexists. split; reflexivity.
Qed.

Print Assumptions base_apart.
Print Assumptions filled_certificate.
Print Assumptions base_certified.
Print Assumptions all_prefixes.
Print Assumptions admission_fails.
Print Assumptions single_fails.
Print Assumptions bodies_fail.
