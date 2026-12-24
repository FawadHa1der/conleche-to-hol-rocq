(** Type checking a recursive decision visits both branches. The
    checking mode uses the same fuel at each application in this spine. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase.
From Joint Require Import SyncFilter SyncDetect.
From Joint Require GatesMask GatesMaskTyping GatesCount ArrowReader.

Definition start := EApp (EConst nameF [one]) select.
Definition expected b := EApp (EApp select (branch_index b)) (TwinStep.ctor b one).
Definition both := EPi nameL BDefault (expected true)
  (EPi nameR BDefault (expected false) front_type).

Lemma base f : synth f start = timed 6 f both.
Proof. destruct f as [|[|[|[|[|[|f]]]]]];reflexivity. Qed.

Lemma application n e x :
  synth (S n) (EApp e x) =
  (ft <- synth (S n) e ;;
   ft <- whnf_method (checker n ds []) empty_context ft ;;
   match ft with
   | EPi _ _ domain body =>
       _ <- (atp <- synth (S n) x ;;
             ok <- application_type_defeq (checker n ds []) empty_context x domain atp ;;
             require ok TypeMismatch) ;;
       Accept (instantiate body x)
   | _ => Reject ExpectedPi
   end).
Proof. reflexivity. Qed.

Lemma early l r k c j b f : f < 6 ->
  synth f (gate (index k c) (major j b) l r) = Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|]. intro lt.
  change (synth (S f) (EApp (EApp (EApp (EApp start l) r) (index k c)) (major j b)) =
    Decline OutOfFuel).
  rewrite application,(application _ _ (index k c)),(application _ _ r),(application _ _ l),base.
  unfold timed. now rewrite (proj2 (Nat.leb_gt _ _) lt).
Qed.

Definition suitable e t := EagerPolicy.is_eager_reduce_argument e = false /\
  forall n b, conv (5+n) (expected b) t = Accept true.

Lemma leaf b : suitable (output b) truth.
Proof. split;[destruct b;reflexivity|intros;destruct b0;reflexivity]. Qed.

Lemma node l r k c j b :
  suitable (gate (index k c) (major j b) l r) (target k c j b).
Proof. split;[reflexivity|intros n d;destruct k,d;reflexivity]. Qed.

Lemma minor n x b t : suitable x t ->
  application_type_defeq (checker (5+n) ds []) empty_context x (expected b) t = Accept true.
Proof. intros [e ok]. unfold application_type_defeq. rewrite e. apply ok. Qed.

Definition valid f e := forall t, synth f e = Accept t -> suitable e t.

Lemma children n l r : valid (6+n) l -> valid (6+n) r ->
  synth (6+n) (EApp (EApp start l) r) =
    (_ <- synth (6+n) l ;; _ <- synth (6+n) r ;; Accept front_type).
Proof.
  intros a b. change (6+n) with (S (5+n)) in *.
  rewrite application,(application _ _ l),base. cbn [timed Nat.leb Syntax.bind].
  unfold both. change (5+n) with (S (4+n)) in *. unfold timed. cbn [Nat.add Nat.leb Syntax.bind].
  rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
  destruct (synth (S (S (S (S (S (S n)))))) l) as [t| |] eqn:p;try reflexivity.
  cbn [Syntax.bind]. pose proof (minor n true (a _ p)) as u1. cbn [Nat.add] in u1. rewrite u1.
  assert (i : instantiate (EPi nameR BDefault (expected false) front_type) l =
    EPi nameR BDefault (expected false) front_type) by reflexivity.
  cbn [Syntax.bind require]. rewrite i,CrossBase.whnf_pi. cbn [Syntax.bind].
  destruct (synth (S (S (S (S (S (S n)))))) r) as [u| |] eqn:q;try reflexivity.
  cbn [Syntax.bind]. pose proof (minor n false (b _ q)) as u2. cbn [Nat.add] in u2. rewrite u2. reflexivity.
Qed.

Theorem recurse n l r k c j b : valid (6+n) l -> valid (6+n) r ->
  synth (6+n) (gate (index k c) (major j b) l r) =
    (_ <- synth (6+n) l ;; _ <- synth (6+n) r ;;
     verdict (6+n) k c b (target k c j b)).
Proof.
  intros a d. rewrite <-infer_call.
  change (gate (index k c) (major j b) l r) with
    (EApp (EApp (EApp (EApp start l) r) (index k c)) (major j b)).
  change (call k c j b) with (EApp (EApp front (index k c)) (major j b)).
  change (6+n) with (S (5+n)).
  rewrite (application _ _ (major j b)),(application _ _ (index k c)).
  pose proof (children a d) as t. change (6+n) with (S (5+n)) in t. rewrite t. destruct (synth (S (5+n)) l), (synth (S (5+n)) r);reflexivity.
Qed.

Print Assumptions base.
Print Assumptions application.
Print Assumptions early.
Print Assumptions leaf.
Print Assumptions node.
Print Assumptions minor.
Print Assumptions children.
Print Assumptions recurse.
