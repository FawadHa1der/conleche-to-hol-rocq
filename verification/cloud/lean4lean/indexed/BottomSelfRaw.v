(** For an arbitrary pair of annotations a,b, raw conversion
    of (I_a I_b) against its reduct I_b checks the inferred types.
    Proof irrelevance short-circuits reduction even on the negative path. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomSelf BottomCompare.

From Joint Require Import BottomSelfBill.
From Joint Require BottomRawInfer.

Definition fee a b := S (Nat.max 2 (Nat.max (S (R a)) (bill a b))).

Section Ambient.
Variable env : environment.
Variable g : context.
Definition read n := infer_method (inference_only (checker n env [])) g.

Lemma raw t u a b f :
  core_supported env t=true -> core_supported env u=true ->
  (forall rec n, core_quick rec n g t u=Accept None) ->
  (forall rec, core_true_shortcut rec env g t u=Accept false) ->
  (read 1 t=Decline OutOfFuel \/ read 1 t=Accept (paint a)) ->
  (forall n, read (2+n) t=Accept (paint a)) ->
  (forall n, read (2+n) u=Accept (paint b)) ->
  defeq f env [] g t u =
    if fee a b <=? f then Accept (same a b) else Decline OutOfFuel.
Proof.
  intros st su quick short low left right.
  destruct f as [|n];[reflexivity|].
  unfold defeq. rewrite st,su. cbn [andb]. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. rewrite quick,short. cbn [Syntax.bind].
  unfold core_proof_irrel.
  change (infer_method (inference_only (checker ?k env [])) g) with (read k).
  assert (lowf : forall k, k<=2 -> (fee a b <=? k)=false) by (intros;apply Nat.leb_gt;unfold fee;lia).
  destruct n as [|[|n]];[rewrite lowf by lia;reflexivity|rewrite lowf by lia|].
  - destruct low as [e|e];rewrite e;[reflexivity|].
    cbn [Syntax.bind]. unfold sort_of.
    assert (miss : read 1 (paint a)=Decline OutOfFuel) by exact (@starved env a false g).
    unfold read in miss. now rewrite miss.
  - change (S (S n)) with (2+n). rewrite left,right. cbn [Syntax.bind].
    change (2+n) with (S (S n)). rewrite BottomRawInfer.universe. cbn [Syntax.bind].
    rewrite BottomLevel.zero.
    change (defeq_method (inference_only ?k)) with (defeq_method k).
    pose proof (BottomCompare.compare env a b (S (S n)) g) as cmp.
    unfold BottomCompare.conv in cmp. rewrite cmp.
    unfold fee,R. change (S ?k <=? S (S (S n))) with (k <=? S (S n)).
    destruct (Nat.leb_spec (S (ShapeBase.right_depth (AtomView.shape a))) (S (S n))),
      (Nat.leb_spec (bill a b) (S (S n))).
    all: match goal with |- context[?m <=? ?k] => destruct (Nat.leb_spec m k);try lia;reflexivity end.
Qed.

Theorem forward a b f :
  defeq f env [] g (body (apply_id a b)) (body (ident b)) =
    if fee a (arr b b) <=? f then Accept (same a (arr b b)) else Decline OutOfFuel.
Proof.
  apply raw;[apply call_support|apply support|reflexivity|reflexivity| | |];
    unfold read;[left|intro|intro];rewrite ?unchecked_call,?unchecked_ident;reflexivity.
Qed.

Theorem backward a b f :
  defeq f env [] g (body (ident b)) (body (apply_id a b)) =
    if fee (arr b b) a <=? f then Accept (same (arr b b) a) else Decline OutOfFuel.
Proof.
  apply raw;[apply support|apply call_support|reflexivity|reflexivity| | |];
    unfold read;[right|intro|intro];rewrite ?unchecked_call,?unchecked_ident;reflexivity.
Qed.

Definition direct a := Nat.max (6+L a) (2+R a).
Definition reverse a := Nat.max (5+L a) (3+R a).
Definition repair a := Nat.max (3+R a) (S (bill (arr a a) (arr a a))).

Theorem both a f :
  defeq f env [] g (body (self a)) (body (ident a)) =
    (if direct a <=? f then Accept false else Decline OutOfFuel) /\
  defeq f env [] g (body (ident a)) (body (self a)) =
    (if reverse a <=? f then Accept false else Decline OutOfFuel).
Proof.
  destruct (double a) as [s [t [u v]]]. unfold self. rewrite forward,backward,s,t.
  assert (p : fee a (arr a a)=direct a) by (unfold fee,direct;rewrite u;lia).
  assert (q : fee (arr a a) a=reverse a).
  { unfold fee,reverse. rewrite v. change (R (arr a a)) with (S (R a)). lia. }
  now rewrite p,q.
Qed.

Theorem repaired a f :
  defeq f env [] g (body (fixed a)) (body (ident a)) =
    (if repair a <=? f then Accept true else Decline OutOfFuel) /\
  defeq f env [] g (body (ident a)) (body (fixed a)) =
    (if repair a <=? f then Accept true else Decline OutOfFuel).
Proof.
  unfold fixed. rewrite forward,backward,(proj2 (agrees _ _) eq_refl).
  assert (p : fee (arr a a) (arr a a)=repair a).
  { unfold fee,repair. change (R (arr a a)) with (S (R a)). lia. }
  now rewrite p.
Qed.
End Ambient.

Theorem asymmetry a :
  reverse a + 1 = direct a /\ R a <= 2+L a \/
  reverse a = direct a /\ R a = 3+L a \/
  reverse a = 1 + direct a /\ R a >= 4+L a.
Proof. unfold direct,reverse. lia. Qed.

Print Assumptions raw.
Print Assumptions forward.
Print Assumptions backward.
Print Assumptions both.
Print Assumptions repaired.
Print Assumptions asymmetry.
