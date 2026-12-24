(** Closing the sharp examples. An identity redex changes the
    comparison route at every depth. Both endpoints are selectors. *)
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

Definition selector d i := Arrows.lam atom (Arrows.lam atom (slot d i)).
Definition result_type d := tower (S (S d)).
Definition redex d := Arrows.app (Arrows.lam (result_type d) (var 0)) (selector d 0).

Section Labels.
Variable bit : nat -> bool.

Lemma inferred d i : i<2 ->
  analyze bit [] (selector d i)=(1,returns (result_type d)).
Proof.
  intro range. unfold selector,result_type. cbn [analyze].
  rewrite (@AtomTight.cost bit d [atom;atom] i
    ltac:(destruct i as [|[|i]];[reflexivity|reflexivity|lia])).
  destruct d;reflexivity.
Qed.

Lemma cheap d : self bit (result_type d)<=d+2.
Proof. unfold result_type. rewrite Nat.add_comm. apply tower_cost. lia. Qed.

Lemma expanded d :
  analyze bit [] (redex d)=(Nat.max 1 (self bit (result_type d)),returns (result_type d)).
Proof.
  unfold redex.
  change (apply_cost bit (1,returns (arr (result_type d) (result_type d)))
    (analyze bit [] (selector d 0))=(Nat.max 1 (self bit (result_type d)),returns (result_type d))).
  rewrite inferred by lia. unfold apply_cost,supplied,self. cbn [snd fst].
  rewrite (proj2 (AtomCompare.agrees bit _ _) eq_refl).
  now rewrite !Nat.max_assoc,Nat.max_id.
Qed.

Lemma off d i : price bit (selector d i) (redex d) (result_type d)=d+3.
Proof.
  rewrite price_step. change (S (fallback bit (result_type d))=d+3).
  pose proof (cheap d) as low.
  unfold self,result_type in low. unfold fallback,result_type. rewrite rightmost. lia.
Qed.

Lemma unroll t u n a :
  expr_eqb (body bit t) (body bit u)=false ->
  price bit t u a=n -> 1<=n ->
  price bit (Arrows.lam atom t) (Arrows.lam atom u) (arr atom a)=S n /\
  expr_eqb (body bit (Arrows.lam atom t)) (body bit (Arrows.lam atom u))=false.
Proof.
  intros neq cost pos.
  assert (different :
    expr_eqb (body bit (Arrows.lam atom t)) (body bit (Arrows.lam atom u))=false).
  { rewrite !AtomProof.lambda. cbn [expr_eqb]. now rewrite neq,andb_false_r. }
  split;[|exact different].
  rewrite price_step.
  destruct (core_alpha_eq _ _) eqn:k.
  - unfold core_alpha_eq in k. destruct (core_alpha 256 _ _) as [[|] r] eqn:s;[|discriminate].
    apply core_alpha_sound in s. congruence.
  - rewrite cost,unit. lia.
Qed.

Lemma direct d : price bit (selector d 0) (selector d 1) (result_type d)=d+3+2.
Proof.
  destruct (@unroll (slot d 0) (slot d 1) (d+3) (tower d)
    (distinct bit d 0 1 ltac:(lia)) (exact_price bit d) ltac:(lia)) as [inner miss].
  unfold selector,result_type. rewrite Nat.add_comm with (n:=d+3).
  exact (proj1 (@unroll _ _ _ _ miss inner ltac:(lia))).
Qed.

Theorem closed d : witness bit [] (selector d 0) (redex d) (selector d 1) (result_type d) (d+3).
Proof.
  pose proof (cheap d) as bound. unfold witness.
  split;[exists 1;split;[apply inferred;lia|lia]|].
  split;[eexists;split;[apply expanded|lia]|].
  split;[exists 1;split;[apply inferred;lia|lia]|].
  rewrite direct,off,(reverse_price bit (redex d)),off. repeat split;lia.
Qed.

Lemma scoped d i : i<2 -> Arrows.scoped 0 (selector d i).
Proof.
  intro le. apply (@DLeafMachine.scope bit [] _ (result_type d)).
  apply AtomProof.of_synth. rewrite <-AtomCost.source,inferred by assumption. reflexivity.
Qed.

Theorem reduce d f :
  whnf f ds [] empty_context (body bit (redex d)) =
  if 2 <=? f then Accept (body bit (selector d 0)) else Decline OutOfFuel.
Proof.
  assert (pg : ArrowMachine.program empty_context (body bit (redex d))).
  { exists 0,(label_type bit),(redex d). split;[intros i h;lia|].
    split;[split;[cbn [Arrows.scoped];lia|apply scoped;lia]|reflexivity]. }
  rewrite (ArrowMachine.public_core [] f pg (AtomEquality.supported bit _)).
  destruct f as [|f];[reflexivity|].
  etransitivity;[exact (ArrowMachine.apply_batch ds [] empty_context NameAnon BDefault
    (etch (label_type bit) (result_type d)) (EBVar 0) (body bit (selector d 0)) [] f)|destruct f;reflexivity].
Qed.

Theorem sharp_closed f : 3<=f ->
  exists t u v, gap bit [] t u v f /\
    whnf f ds [] empty_context (body bit u)=Accept (body bit t).
Proof.
  intro room. pose (d:=f-3). exists (selector d 0),(redex d),(selector d 1).
  split.
  - replace f with (d+3) by (unfold d;lia). apply (to_gap (closed d)).
  - now rewrite reduce,(proj2 (Nat.leb_le 2 f) ltac:(lia)).
Qed.

End Labels.

Print Assumptions inferred.
Print Assumptions expanded.
Print Assumptions off.
Print Assumptions direct.
Print Assumptions closed.
Print Assumptions reduce.
Print Assumptions sharp_closed.
