(** Sometimes a witness must descend many lambdas. At every n
    these closed endpoints admit exactly the two-unit gap at n+3,
    but no intermediate with fewer than n leading lambdas fits. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

From Joint Require AtomEquality.
From Joint Require Import AtomPrice.
From Joint Require AtomRaw AtomTight AtomDecision.
From Joint Require Import FlipCost.
From Joint Require FlipPublic ShapeAlphaBase.
From Joint Require Import FlipCap.
From Joint Require Import FlipRoute.
From Joint Require FlipChain.
Import AtomTight.
From Joint Require Import FlipSharp.
From Joint Require ArrowMachine.
From Joint Require FlipClosed.
From Joint Require FlipBoundary.
From Joint Require FlipBridge.
From Joint Require FlipTariff.
From Joint Require FlipClosure.
From Joint Require FlipDiagonal.
From Joint Require FlipBind.

Fixpoint left_comb n :=
  match n with 0 => atom | S k => arr (left_comb k) atom end.
Definition domain n := match n with 0 => left_comb 26 | S _ => atom end.

Fixpoint pack n t :=
  match n with 0 => t | S k => Arrows.lam (domain k) (pack k t) end.
Fixpoint block n :=
  match n with 0 => FlipClosed.result_type 0 | S k => arr (domain k) (block k) end.
Fixpoint prefix (t:tm Arrows.tree) :=
  match t with Arrows.lam _ b => S (prefix b) | _ => 0 end.

Definition start n := pack n (FlipClosed.selector 0 0).
Definition turn n := pack n (FlipClosed.redex 0).
Definition stop n := pack n (FlipClosed.selector 0 1).

Section Labels.
Variable bit : nat -> bool.

Lemma growth a : 256<weight (arr a atom) ->
  self bit (arr a atom)=S (Nat.max (self bit a) 1).
Proof.
  intro big. unfold self. cbn [AtomCompare.bill]. unfold core_alpha_eq.
  rewrite FlipCap.size,(proj2 (Nat.leb_gt _ _) big).
  cbn [fst]. rewrite (proj2 (AtomCompare.agrees bit a a) eq_refl).
  now rewrite (unit_bill bit).
Qed.

Lemma fee : self bit (domain 0)=3.
Proof.
  change (self bit (arr (left_comb 25) atom)=3).
  rewrite growth by (change (256<269);lia).
  change (S (Nat.max (self bit (arr (left_comb 24) atom)) 1)=3).
  rewrite growth by (change (256<259);lia).
  now rewrite (@compressed bit (left_comb 24) ltac:(change (249<=256);lia)).
Qed.

Lemma triple n G :
  FlipBind.triple bit G (start n) (turn n) (stop n) (block n) (n+3).
Proof.
  revert G. unfold start,turn,stop. induction n as [|n ih];intro G.
  - apply FlipBind.start.
  - cbn [pack block]. apply (FlipBind.bind (f:=n+3));[lia| |apply ih].
    destruct n;[rewrite fee;lia|change (self bit atom<=S n+3);rewrite unit;lia].
Qed.

Lemma wall n : self bit (block (S n))=S n+3.
Proof.
  induction n as [|n ih].
  - pose proof (children bit (domain 0) (block 0)) as branch.
    specialize (triple 1 []) as [[_ [_ [_ [upper _]]]] _]. rewrite fee in branch.
    change (self bit (arr (domain 0) (block 0))=4).
    change (self bit (arr (domain 0) (block 0))<=4) in upper. lia.
  - pose proof (children bit (domain (S n)) (block (S n))) as branch.
    specialize (triple (S (S n)) []) as [[_ [_ [_ [upper _]]]] _].
    change (S (Nat.max (self bit (domain (S n))) (self bit (block (S n))))<=
            Nat.max 2 (self bit (block (S (S n))))) in branch. lia.
Qed.

Lemma literal t u : body bit t=body bit u -> prefix t=prefix u.
Proof.
  revert u. induction t as [i|x t ih|g h w j];intros [k|y u|g' v];try discriminate;try reflexivity.
  rewrite !AtomProof.lambda. intro eq. injection eq as _ sub.
  cbn [prefix]. now rewrite (ih _ sub).
Qed.

Lemma leading n t : n<=prefix (pack n t).
Proof. induction n;cbn [pack prefix];lia. Qed.

Lemma forced n u :
  price bit (start n) u (block n)<=n+3 -> n<=prefix u.
Proof.
  revert u. induction n as [|n ih];intro u;[lia|].
  rewrite price_step. destruct (core_alpha_eq _ _) eqn:k.
  - intro. apply shortcut in k. rewrite <-(@literal _ _ k). apply leading.
  - assert (cost : S n+3 < S (fallback bit (block (S n)))).
    { pose proof (wall n) as limit. unfold self in limit. unfold fallback. lia. }
    unfold start at 1. cbn [pack]. destruct u as [i|y v|g z];try lia.
    change (S (Nat.max (self bit (domain n)) (price bit (start n) v (block n)))<=S n+3 ->
            S n<=S (prefix v)). intro le. specialize (ih v ltac:(lia)). lia.
Qed.

Theorem necessary n u :
  AtomEquality.test bit [] (start n) u (n+3)=Accept tt -> n<=prefix u.
Proof.
  intro ok. destruct (@FlipPublic.extract bit [] _ _ _ ok)
    as [m [k [a [b [src [_ [_ [_ [_ [_ bound]]]]]]]]]].
  destruct (triple n []) as [[[i [first _]] _] _].
  rewrite first in src. injection src as _ <-. apply forced,bound.
Qed.

Theorem exact n :
  gap bit [] (start n) (turn n) (stop n) (n+3) /\ prefix (turn n)=n /\
  (forall u, AtomEquality.test bit [] (start n) u (n+3)=Accept tt -> n<=prefix u).
Proof.
  split;[apply (to_gap (proj1 (triple n [])))|].
  split;[|apply necessary].
  unfold turn. induction n;[reflexivity|]. cbn [pack prefix]. now rewrite IHn.
Qed.

End Labels.

Print Assumptions fee.
Print Assumptions triple.
Print Assumptions wall.
Print Assumptions forced.
Print Assumptions necessary.
Print Assumptions exact.
