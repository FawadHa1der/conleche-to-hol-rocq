(** A sequence of genuine dependencies in execution order.
    Links are checked against the preceding syntactic environment.
    No link assumes successful admission, freshness or typing. *)
(** A complete synthesis test at the original bottom interpretation.
    Bottom itself is a product, but its domain is a sort. A translated
    argument can only have a type convertible to a product. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld.

From Joint Require BottomProgram BottomAdmit BottomCompare BottomSelf BottomView.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream PrefixMatchAlias MotiveDeclHistory.
From Joint Require PrefixMatchInst BottomBatch BottomRun AfterBatch.

From Joint Require Import ReferenceType.
From Joint Require ReferenceInfer BottomCost BottomCheck BottomPublic AtomCost.
From LeanPort Require Import Primitives Declarations.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

From Joint Require Import ReferencePublic BottomAdmit.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof.

From Joint Require Import ReferenceAdmit.
From Joint Require LimitGate BottomHistory.

From Joint Require ReferenceExtend AfterRun.

Record step := {
  key : name;
  mode : style;
  source : name;
  domain : tree;
  range : tree;
  argument : tm tree;
  target : tree
}.
Definition request i := submit (mode i) (key i) [] (paint (target i)) (call (source i) (argument i)).
Definition put e i := extend e (key i) (mode i) (source i) (argument i) (target i).
Definition present e i := exists r v,
  find_decl (source i) e=Some (entry r (source i) [] (paint (arr (domain i) (range i))) v).
Definition price i := charge (domain i) (range i) (mode i) (argument i) (target i).
Definition permitted i := name_mem (key i) reserved_names=false.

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
  intros pieces val (r & v & hit).
  assert (next : chunks (put e i)) by now apply constant_ok.
  split.
  - intros [old yes]. destruct (proj2 (BottomHistory.validation pieces) old) as (tr & E & state).
    apply (@ReferenceExtend.bridge e (source i) r (domain i) (range i) v hit tr E state
      (key i) (mode i) (argument i) (target i) f out val) in yes as (-> & cert & ok).
    exact (conj eq_refl (conj (realize cert) ok)).
  - intros (-> & valid & ok).
    pose proof (proj1 (ReferenceExtend.peel valid)) as old. split;[assumption|].
    destruct (proj2 (BottomHistory.validation pieces) old) as (tr & E & state).
    apply (proj2 (@ReferenceExtend.bridge e (source i) r (domain i) (range i) v hit tr E state
      (key i) (mode i) (argument i) (target i) f _ val)).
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
