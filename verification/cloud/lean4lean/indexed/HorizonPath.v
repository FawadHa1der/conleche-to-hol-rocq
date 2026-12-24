(** A path can use different environments and different fuel budgets
    on each edge. Its length does not enter the direct fuel bound. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.
From Joint Require HorizonTag.
From Joint Require HorizonReverse.
From Joint Require HorizonCompare.
From Joint Require HorizonInfer.
From Joint Require Import HorizonPublic.
From Joint Require FlipPublic FlipChain FlipSharp FlipClosed FlipBoundary
  FlipBridge FlipClosure FlipTariff FlipDiagonal.

Definition preserves e := find_decl LimitDecl.nameB e=Some LimitGate.indB.

Section Paths.
Variable bit : nat -> bool.
Variable G : list Arrows.tree.

Definition edge f t u := exists e k, preserves e /\ k<=f /\ test e bit G t u k=Accept tt.
Fixpoint travel f t (via:list (tm Arrows.tree)) u : Prop :=
  match via with
  | [] => edge f t u
  | v::rest => edge f t v /\ travel f v rest u
  end.

Lemma lift f t u : edge f t u <-> AtomEquality.test bit G t u f=Accept tt.
Proof.
  split.
  - intros (e & k & live & le & ok). rewrite transfer in ok by exact live.
    rewrite AtomDecision.accepted in *. intuition lia.
  - intro ok. exists ds,f. exact (conj HorizonBase.base (conj (le_n _) ok)).
Qed.

Lemma flatten f t via u :
  travel f t via u <-> FlipChain.walk bit G f t via u.
Proof.
  revert t. induction via as [|v l ih];intro t;cbn [travel FlipChain.walk].
  - apply lift.
  - now rewrite lift,ih.
Qed.

Theorem price f t u :
  (exists via, travel f t via u) <->
  (exists k, FlipTariff.target bit G t u=Some k /\ k<=f).
Proof. rewrite <-FlipClosure.exact_budget. split;intros [via h];exists via;now apply flatten. Qed.

Theorem direct f t via u : travel f t via u ->
  forall e, preserves e -> test e bit G t u (f+2)=Accept tt.
Proof.
  intros path e live. rewrite transfer by exact live.
  apply flatten in path. exact (FlipChain.path path).
Qed.

Theorem compress f t via u : travel f t via u ->
  exists w, (w=t \/ Arrows.step w t) /\
    forall e d, preserves e -> preserves d ->
      test e bit G t w f=Accept tt /\ test d bit G w u f=Accept tt.
Proof.
  intro path. apply flatten in path.
  destruct (FlipClosure.insert (FlipClosure.compose path)) as [w [h [a b]]].
  exists w. split;[exact (FlipBridge.contracts h)|].
  intros e d x y. rewrite (@transfer e x),(@transfer d y). auto.
Qed.
End Paths.

Theorem boundary bit e f : preserves e ->
  ((forall t u v, test e bit [] t u f=Accept tt -> test e bit [] u v f=Accept tt ->
    test e bit [] t v f=Accept tt) <-> f<=2).
Proof.
  intro live. rewrite <-(FlipBoundary.boundary bit). unfold FlipBoundary.trans_at.
  split;intros p t u v;specialize (p t u v);now rewrite !(@transfer e live) in *.
Qed.

Theorem sharp bit f : 3<=f -> exists t u, forall e, preserves e ->
  test e bit [] t u f=Accept tt /\ test e bit [] u t f=Accept tt /\
  test e bit [] t t f=Decline OutOfFuel /\ test e bit [] t t (f+1)=Decline OutOfFuel /\
  test e bit [] t t (f+2)=Accept tt.
Proof.
  intro le. destruct (@FlipDiagonal.return_path bit f le) as (t & u & gap).
  exists t,u. intros e live. now rewrite !(@transfer e live).
Qed.

Print Assumptions lift.
Print Assumptions flatten.
Print Assumptions price.
Print Assumptions direct.
Print Assumptions compress.
Print Assumptions boundary.
Print Assumptions sharp.
