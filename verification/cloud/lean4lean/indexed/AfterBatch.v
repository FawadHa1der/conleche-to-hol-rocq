(** Permuting any batch of non-referencing programs preserves validity
    and certifiability. Axioms need only a valid type. Bodies at the
    other three styles may be arbitrary, including ill-scoped terms. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream FamilyBlocks LimitDecl LimitHistory
  LimitTelescope LimitDependent LimitGate TwinHead TwinTyped BodyChecks SwitchTyping
  DecisionChurch DLeafAlgebra DLeafSimple DLeafDecide Arrows LabelledProgram Universal.
From Joint Require TwinHeadCore TwinHeadSchedule DecisionRigid DecisionRigidBase
  DecisionRigidSteps TwinSpectrumOpen MotiveDeclExact DLeafExact DLeafPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MixedLookup.
From Stdlib Require Import Sorting.Permutation.
From Joint Require Import AfterBase AfterWorld AfterAlgebra AfterHistory
  AtomView AtomAdmit MotiveDeclHistory.

Lemma axiom env bit n t a : chunks env -> In small env ->
  (realizable (add bit env n assumption t a) <->
   realizable env /\ find_decl n env=None).
Proof.
  intros formed mem. split.
  - intro ok. destruct (peel ok) as [old [fresh _]]. auto.
  - intros [old fresh].
    destruct (proj2 (validation formed) old) as (tr & E & state).
    pose proof (AfterWorld.from_history formed mem state) as w.
    set (T:=read_tree (tag bit) a).
    pose (ci:=Build_VConstVal (Build_VConstant 0 T) n).
    assert (typed : VHasType E 0 [] T (VSort VLZero)).
    { unfold T. rewrite (@through_tree bit a (tag bit) (fun i => eq_refl)).
      apply (AfterAlgebra.proposition w). }
    assert (well : VConstantWF E (vcv_const ci)).
    { split;[now exists VLZero|].
      exact (proj1 (VIsDefEq_closedN (VEnvWF_closed (AfterWorld.well w)) typed I)). }
    assert (exists F, venv_add_const E n (vcv_const ci)=Some F) as [F install].
    { unfold venv_add_const. rewrite (MotiveDeclHistory.unused state fresh). eexists;reflexivity. }
    exists (VDAxiom ci::tr),F. split.
    + change (scan (entry assumption n [] (paint bit a) (ESort LZero)::env)=Some (VDAxiom ci::tr)).
      exact (entry_scan assumption n (eq_refl : read [] 0 (ESort LZero)=Some (VSort VLZero))
        (read_header bit a) (parsed state)).
    + exact (VEnvDeclsWF_decl (@VDeclWF_axiom E F ci well install) (PrefixMatchBridge.history state)).
Qed.

Record item := {
  key : name;
  mode : style;
  label : nat -> bool;
  term : tm tree;
  header : tree
}.

Definition put env i := add (label i) env (key i) (mode i) (term i) (header i).

Definition good i := mode i=assumption \/
  DLeafDecide.synth (label i) [] (term i)=Some (classify (label i) (header i)).

Lemma one env i : chunks env -> In small env ->
  (realizable (put env i) <->
   realizable env /\ find_decl (key i) env=None /\ good i).
Proof.
  intros formed mem. unfold good,put. destruct (mode i).
  1: rewrite axiom by assumption; tauto.
  all: rewrite AfterHistory.exact by (assumption || discriminate);intuition discriminate.
Qed.

Fixpoint install env xs :=
  match xs with [] => env | i::ys => put (install env ys) i end.

Lemma formed env xs : chunks env -> chunks (install env xs).
Proof.
  intro h. induction xs;[assumption|]. cbn [install]. unfold put,add. now apply constant_ok.
Qed.

Lemma present env xs : In small env -> In small (install env xs).
Proof.
  intro h. induction xs;[assumption|]. right;assumption.
Qed.

Lemma fresh env xs n :
  find_decl n (install env xs)=None <->
  ~In n (map key xs) /\ find_decl n env=None.
Proof.
  induction xs as [|i xs ih];[cbn;tauto|].
  cbn [install map In]. unfold put,add. cbn [find_decl].
  assert (eq : forall s ps ty e, decl_name (entry s (key i) ps ty e) = key i)
    by (destruct s;reflexivity).
  rewrite eq. destruct (name_eqb n (key i)) eqn:h.
  - apply name_eqb_eq in h. split;[discriminate|intros [bad _];apply False_ind,bad;auto].
  - assert (ne : key i <> n) by (intro e;rewrite e,name_eqb_refl in h;discriminate).
    rewrite ih. tauto.
Qed.

Definition independent env xs :=
  NoDup (map key xs) /\ Forall (fun i => find_decl (key i) env=None /\ good i) xs.

Theorem batch env xs : chunks env -> In small env ->
  (realizable (install env xs) <-> realizable env /\ independent env xs).
Proof.
  intros c h. unfold independent.
  induction xs as [|i xs ih].
  - cbn [install map]. split;[intro r;repeat split;try constructor;assumption|tauto].
  - cbn [install map]. rewrite (one _ (formed xs c) (present xs h)),ih,fresh.
    rewrite NoDup_cons_iff,Forall_cons_iff. tauto.
Qed.

Theorem certified_batch env xs : chunks env -> In small env ->
  (certifiable (install env xs) <-> certifiable env /\ independent env xs).
Proof.
  intros c h. rewrite (validation (formed xs c)),(validation c). now apply batch.
Qed.

Theorem reorder env xs ys : chunks env -> In small env -> Permutation xs ys ->
  (realizable (install env xs) <-> realizable (install env ys)) /\
  (certifiable (install env xs) <-> certifiable (install env ys)).
Proof.
  intros c h perm.
  assert (same : independent env xs <-> independent env ys).
  { unfold independent. rewrite !Forall_forall. split;intros [unique all];split.
    - exact (Permutation_NoDup (Permutation_map key perm) unique).
    - intros i hit. exact (all i (Permutation_in _ (Permutation_sym perm) hit)).
    - exact (Permutation_NoDup (Permutation_map key (Permutation_sym perm)) unique).
    - intros i hit. exact (all i (Permutation_in _ perm hit)). }
  rewrite !batch,!certified_batch by assumption. now rewrite same.
Qed.

Print Assumptions axiom.
Print Assumptions one.
Print Assumptions fresh.
Print Assumptions batch.
Print Assumptions certified_batch.
Print Assumptions reorder.
