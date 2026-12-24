(** Multiple heterogeneous declarations in execution order. References
    may target earlier additions, including repeated use of one name
    at multiple call depths. Only the signatures are required up front. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.
From Joint Require Import SpineAdmit.
From Joint Require SpineExtend.

Record step := {
  label : name;
  mode : style;
  operators : list edge;
  argument : tm tree;
  target : tree
}.
Definition request i :=
  SpineAdmit.request (label i) (mode i) (operators i) (argument i) (target i).
Definition put e i := extend e (label i) (mode i) (operators i) (argument i) (target i).
Definition present e i := Forall (found e) (operators i).
Definition price i := charge (mode i) (operators i) (argument i) (target i).
Definition permitted i := name_mem (label i) reserved_names=false.

Fixpoint install e xs :=
  match xs with []=>e | i::ys=>install (put e i) ys end.
Fixpoint linked e xs :=
  match xs with
  | []=>True
  | i::ys=>mode i<>assumption /\ present e i /\ linked (put e i) ys
  end.
Fixpoint limit xs :=
  match xs with []=>0 | i::ys=>Nat.max (price i) (limit ys) end.

Lemma before e i f out : chunks e -> mode i<>assumption -> present e i ->
  (realizable e /\ admit f e (request i)=Accept out <->
   out=put e i /\ realizable out /\ permitted i /\ price i<=f).
Proof.
  intros pieces val hit.
  assert (next : chunks (put e i)) by now apply constant_ok.
  split.
  - intros [old yes]. destruct (proj2 (BottomHistory.validation pieces) old) as (tr & E & state).
    apply (@SpineExtend.bridge e tr E state (operators i) hit
      (label i) (mode i) (argument i) (target i) f out val) in yes as (-> & cert & ok).
    exact (conj eq_refl (conj (realize cert) ok)).
  - intros (-> & valid & ok).
    pose proof (proj1 (SpineExtend.peel valid)) as old. split;[assumption|].
    destruct (proj2 (BottomHistory.validation pieces) old) as (tr & E & state).
    apply (proj2 (@SpineExtend.bridge e tr E state (operators i) hit
      (label i) (mode i) (argument i) (target i) f _ val)).
    exact (conj eq_refl (conj (proj2 (BottomHistory.validation next) valid) ok)).
Qed.

Theorem replay e xs f out : chunks e -> linked e xs ->
  (realizable e /\ check_declarations f e (map request xs)=Accept out <->
   out=install e xs /\ certifiable out /\ Forall permitted xs /\ limit xs<=f).
Proof.
  revert e. induction xs as [|i xs ih];intros e c links.
  - cbn [map check_declarations install limit].
    split.
    + intros [old eq]. injection eq as <-. split;[reflexivity|].
      split;[now apply BottomHistory.validation|]. split;[constructor|lia].
    + intros (-> & cert & _). exact (conj (realize cert) eq_refl).
  - destruct links as [val [hit rest]].
    assert (next : chunks (put e i)) by now apply constant_ok.
    specialize (ih _ next rest).
    cbn [map check_declarations install limit]. rewrite Forall_cons_iff,Nat.max_lub_iff.
    split.
    + intros [old ok]. destruct (admit f e (request i)) as [mid|err|why] eqn:ad in ok;try discriminate.
      destruct (proj1 (@before e i f mid c val hit) (conj old ad)) as (-> & step_ok & safe & cost).
      destruct (proj1 ih (conj step_ok ok)) as (-> & cert & names & enough). tauto.
    + intros (-> & cert & [safe names] & [cost enough]).
      destruct (proj2 ih (conj eq_refl (conj cert (conj names enough)))) as [step_ok done].
      destruct (proj2 (@before e i f (put e i) c val hit)
        (conj eq_refl (conj step_ok (conj safe cost)))) as [old ad].
      split;[assumption|]. rewrite ad. exact done.
Qed.

Print Assumptions before.
Print Assumptions replay.
