(** At every fuel d+1 with d >= 2, a two-edge chain can require
    both additional units. Endpoints use the first two assumptions
    under d lambdas. The intermediate program simply reads slot 2. *)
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

Section Labels.
Variable bit : nat -> bool.

Lemma unit : self bit atom=1.
Proof. apply unit_bill. Qed.

Lemma grow p q : self bit (arr p q)<=S (Nat.max (self bit p) (self bit q)).
Proof.
  unfold self. cbn [AtomCompare.bill].
  rewrite (proj2 (AtomCompare.agrees bit p p) eq_refl).
  destruct (core_alpha_eq _ _);lia.
Qed.

Lemma tower_cost d : 1<=d -> self bit (tower d)<=d.
Proof.
  destruct d as [|d];[lia|]. induction d as [|d ih].
  - intro. rewrite (@compressed bit (tower 1) ltac:(change (19<=256);lia)). lia.
  - intro. specialize (ih ltac:(lia)). change (self bit (arr atom (tower (S d)))<=S (S d)).
    eapply Nat.le_trans;[apply grow|]. rewrite unit. lia.
Qed.

Lemma rightmost d : right_depth (shape (tower d))=d.
Proof. induction d;[reflexivity|]. cbn [tower shape right_depth]. now rewrite IHd. Qed.

Definition context3 d := [atom;atom;tower d].
Definition mid : tm Arrows.tree := var 2.

Lemma leg d i : 2<=d -> price bit (slot d i) mid (tower d)=d+1.
Proof.
  intro le. pose proof (@tower_cost d ltac:(lia)) as cap.
  rewrite price_step. assert (missed : core_alpha_eq (body bit (slot d i)) (body bit mid)=false).
  { destruct d;[lia|reflexivity]. }
  rewrite missed. unfold mid.
  assert (fee : fallback bit (tower d)=d).
  { unfold fallback. unfold self in cap. rewrite rightmost. lia. }
  destruct d;[lia|]. change (S (fallback bit (tower (S d)))=S d+1). lia.
Qed.

(** A reusable certificate of the gap, also for closed witnesses. *)
Definition witness G t u v a f :=
  (exists i, analyze bit G t=(i,returns a) /\ S i<=f) /\
  (exists j, analyze bit G u=(j,returns a) /\ S j<=f) /\
  (exists k, analyze bit G v=(k,returns a) /\ S k<=f) /\
  self bit a<=f /\ price bit t u a=f /\ price bit u v a=f /\ price bit t v a=f+2.

Lemma forks d : 2<=d ->
  witness (context3 d) (slot d 0) mid (slot d 1) (tower d) (d+1).
Proof.
  intro le. pose proof (@tower_cost d ltac:(lia)) as bill.
  assert (w : work d<=1) by (destruct d;cbn [work];lia).
  unfold witness. rewrite exact_price,(@leg d 0 le),(reverse_price bit mid),(@leg d 1 le).
  split;[exists (work d);split;[apply cost;reflexivity|lia]|].
  split;[exists 0;split;[reflexivity|lia]|].
  split;[exists (work d);split;[apply cost;reflexivity|lia]|].
  repeat split;lia.
Qed.

Definition gap G t u v f :=
  AtomEquality.test bit G t u f=Accept tt /\
  AtomEquality.test bit G u v f=Accept tt /\
  AtomEquality.test bit G t v f=Decline OutOfFuel /\
  AtomEquality.test bit G t v (f+1)=Decline OutOfFuel /\
  AtomEquality.test bit G t v (f+2)=Accept tt.

Lemma to_gap G t u v a f : witness G t u v a f -> gap G t u v f.
Proof.
  intros [[i [l li]] [[j [b bj]] [[k [r rk]] [type [left [right direct]]]]]].
  unfold gap. rewrite !AtomDecision.public.
  unfold AtomDecision.forecast,AtomDecision.assess. rewrite l,b,r. cbn [fst snd].
  rewrite (proj2 (AtomCompare.agrees bit a a) eq_refl),left,right,direct. cbn [fst snd].
  unfold self in type.
  repeat match goal with
  | |- context [ ?m <=? ?n ] =>
    first [rewrite (proj2 (Nat.leb_le m n) ltac:(lia))
          |rewrite (proj2 (Nat.leb_gt m n) ltac:(lia))]
  end. repeat split.
Qed.

Theorem sharp f : 3<=f -> exists G t u v, gap G t u v f.
Proof.
  intro room. pose (d:=f-1). exists (context3 d),(slot d 0),mid,(slot d 1).
  replace f with (d+1) by (unfold d;lia).
  eapply to_gap. apply forks. unfold d;lia.
Qed.

End Labels.

Print Assumptions grow.
Print Assumptions tower_cost.
Print Assumptions leg.
Print Assumptions forks.
Print Assumptions to_gap.
Print Assumptions sharp.
