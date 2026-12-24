(** A transitive route is realizable by one intermediate program.
    The outer inference budget must remain fixed while the raw
    comparison budget decreases under corresponding lambdas. *)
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

Definition delay (a:Arrows.tree) (t:tm Arrows.tree) :=
  Arrows.app (Arrows.lam a (var 0)) t.

(** At most one identity redex inserted below a lambda prefix. *)
Inductive insertion : tm Arrows.tree -> tm Arrows.tree -> Prop :=
| same t : insertion t t
| outer a t : insertion t (delay a t)
| deeper a t w : insertion t w -> insertion (Arrows.lam a t) (Arrows.lam a w).

Lemma contracts t w : insertion t w -> w=t \/ Arrows.step w t.
Proof.
  induction 1.
  - now left.
  - right. exact (Arrows.beta a (var 0) t).
  - destruct IHinsertion as [->|r];[now left|right;now constructor].
Qed.

Section Labels.
Variable bit : nat -> bool.

Lemma delay_infer G t m a :
  analyze bit G t=(m,returns a) ->
  analyze bit G (delay a t)=(Nat.max 1 (Nat.max m (self bit a)),returns a).
Proof.
  intro input.
  change (apply_cost bit (1,returns (arr a a)) (analyze bit G t)=
    (Nat.max 1 (Nat.max m (self bit a)),returns a)).
  rewrite input. unfold apply_cost,supplied,self. cbn [fst snd].
  rewrite (proj2 (AtomCompare.agrees bit a a) eq_refl).
  now rewrite !Nat.max_assoc,Nat.max_id.
Qed.

Lemma delay_price a t v : price bit (delay a t) v a<=S (fallback bit a).
Proof. rewrite price_step. unfold delay. destruct (core_alpha_eq _ _);lia. Qed.

Lemma under x y s t p q f :
  1<=f -> self bit p<=f-1 -> price bit s t q<=f-1 ->
  price bit (Arrows.lam x s) (Arrows.lam y t) (arr p q)<=f.
Proof. intros. rewrite price_step. destruct (core_alpha_eq _ _);lia. Qed.

Lemma hit a t u : core_alpha_eq (body bit t) (body bit u)=true -> price bit t u a=1.
Proof. intro h. now rewrite price_step,h. Qed.

Theorem build a G t u m fuel f :
  analyze bit G t=(m,returns a) -> S m<=fuel -> f<=fuel ->
  via bit a f (body bit t) (body bit u) ->
  exists w k, analyze bit G w=(k,returns a) /\ S k<=fuel /\
    price bit t w a<=f /\ price bit w u a<=f /\ insertion t w.
Proof.
  revert a G t u m fuel. induction f as [f ih] using lt_wf_ind;intros a G t u m fuel valid enough room.
  rewrite open_via;intros [cheap|[[eq [alpha one]]|next]].
  - exists (delay a t), (Nat.max 1 (Nat.max m (self bit a))).
    split;[apply delay_infer,valid|]. split;[unfold fallback in cheap;unfold self;lia|].
    split;[rewrite reverse_price|split;[|constructor]];exact (Nat.le_trans _ _ _ (delay_price _ _ _) cheap).
  - exists t,m. split;[exact valid|]. split;[exact enough|].
    split;[|split;[|constructor]];rewrite hit;try assumption;congruence.
  - destruct a as [i|p q];[contradiction|].
    destruct t as [i|x s|g v],u as [j|y r|h z];try contradiction.
    rewrite !AtomProof.lambda in next. destruct next as [one [dom step]].
    cbn [analyze] in valid. destruct (analyze bit (x::G) s) as [k [b|e]] eqn:inside;[|discriminate].
    cbn [bind_cost fst snd] in valid. injection valid as <- <- <-.
    change (S (Nat.max 1 k)<=fuel) in enough.
    destruct (ih (f-1) ltac:(lia) b (x::G) s r k fuel inside ltac:(lia) ltac:(lia) step)
      as [w [n [good [small [left [right ins]]]]]].
    exists (Arrows.lam x w),(Nat.max 1 n).
    split;[cbn [analyze];now rewrite good|]. split;[lia|].
    split;[|split;[|now constructor]];apply under;assumption.
Qed.

End Labels.

Print Assumptions contracts.
Print Assumptions delay_infer.
Print Assumptions delay_price.
Print Assumptions under.
Print Assumptions build.
