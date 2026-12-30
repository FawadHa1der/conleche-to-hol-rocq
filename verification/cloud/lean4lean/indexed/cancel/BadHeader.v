(** A declaration without a body suffices to break admission after the
    axiom-first prefix. Abstraction may leave a nonempty context, so the
    obstruction is proved with arbitrary earlier binders. *)
From Cancel Require Import Resolution.
From LeanPort Require Import Syntax Checker Declarations Inductive EnvDeclTheory
  PatternConfluence InjectivityPreservation.
From Joint Require Import PrefixMatchRead PrefixMatchAlias PrefixMatch
  PrefixMatchBridge MotiveDeclHistory.
From FibreCheck Require Origin.
From Reach Require Header Probe Read Retract Gate Batch Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition row := entry assumption NameAnon [] Header.type1 Header.type1.
Definition output := row :: Reorder.base.

Theorem stuck U G : VCtxWF model U G -> ~ VIsType model U G Header.ty.
Proof.
  intros wg h.
  destruct (VIsType_forallE_inv Retract.wf h) as [b rest].
  destruct (VIsType_forallE_inv Retract.wf rest) as [d [u x]].
  assert (w : VCtxWF model U (Header.dom::B::G)) by exact (conj (conj wg b) d).
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero Header.dom (B::G))) as z.
  destruct (align_type w z x) as [v e].
  exact (@variable_stuck U _ 1 u w (ex_intro _ (VSort v) e)).
Qed.

Theorem abstract_stuck U G : VCtxWF Omega.E U G -> ~ VIsType Omega.E U G Header.ty.
Proof.
  intros wg [u ty].
  destruct (abstract_eq Retract.wf validity add wg ty) as (edges&vs&_&_&_&_&_&_&wh&eq).
  exact (stuck wh (ex_intro _ u eq)).
Qed.

Lemma invalid U : ~ VIsType Reorder.T U [] Header.ty.
Proof.
  intros [u h]. exact (@abstract_stuck U [] I
    (ex_intro _ u (proj2 Reorder.same U [] _ _ _ h))).
Qed.

Theorem headers_fail : ~Gate.headers Reorder.base Reorder.T.
Proof.
  intro law. apply (@invalid 0).
  eapply (@law 12 [] Header.type1 Header.ty); [reflexivity|].
  split; [reflexivity|]. eexists. eexists. split; reflexivity.
Qed.

Lemma run : check_declarations 12 Reorder.base [Header.header] = Accept output /\
  scan (firstn 1 output) = Some [Header.item] /\
  scan output = Some (Header.item :: Reorder.trace).
Proof. repeat split; reflexivity. Qed.

Theorem failed : ~realizable output.
Proof.
  assert (go : admit 12 Reorder.base Header.header = Accept output) by reflexivity.
  assert (p : scan Reorder.base = Some Reorder.trace) by reflexivity.
  assert (r : read_plain row = Some Header.item) by reflexivity.
  intro h. exact (@invalid 0 (proj1 (proj2 (Batch.extension p Reorder.history go r) h))).
Qed.

Theorem both_fail :
  Origin.reachable Reorder.base /\
  certified Reorder.base Reorder.trace Reorder.T /\
  ~Gate.headers Reorder.base Reorder.T /\ ~Gate.bodies Reorder.base Reorder.T.
Proof.
  exact (conj loaded (conj (Reorder.cert filled_certificate)
    (conj headers_fail Resolution.bodies_fail))).
Qed.

Theorem certified_path :
  certified [] [] venv_empty /\
  check_declarations 12 [] [Alternative.request] = Accept [Alternative.row] /\
  certified [Alternative.row] [ax] Reorder.A /\
  admit_inductive 8 [Alternative.row] [Probe.family1] [Probe.ctor] [Probe.recd] =
    Accept Reorder.base /\
  Origin.reachable Reorder.base /\
  certified Reorder.base Reorder.trace Reorder.T /\
  check_declarations 12 Reorder.base [Header.header] = Accept output /\
  scan (firstn 1 output) = Some [Header.item] /\
  scan output = Some (Header.item :: Reorder.trace) /\
  Origin.reachable output /\ ~realizable output /\ ~certifiable output.
Proof.
  split; [exact start|]. split; [exact Reorder.axiom_run|].
  split; [exact Reorder.axiom_certified|]. split; [exact Reorder.generated|].
  destruct run as (go&first&whole).
  exact (conj loaded (conj (Reorder.cert filled_certificate) (conj go (conj first (conj whole
    (conj (Origin.ordinary loaded go) (conj failed (fun bad => failed (realize bad))))))))).
Qed.

Theorem counterexample : ~Gap.preserves.
Proof.
  intro law. exact (headers_fail (proj1 (proj1 Gate.criterion law _ _ _ loaded
    (Reorder.cert filled_certificate)))).
Qed.

Print Assumptions stuck.
Print Assumptions abstract_stuck.
Print Assumptions invalid.
Print Assumptions headers_fail.
Print Assumptions run.
Print Assumptions failed.
Print Assumptions both_fail.
Print Assumptions certified_path.
Print Assumptions counterexample.
