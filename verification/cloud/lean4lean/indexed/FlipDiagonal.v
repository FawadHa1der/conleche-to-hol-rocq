(** Even a return path to the same closed term may require both
    extra units. An over-budget application remains under the binders
    and forces proof irrelevance at the bottom of a diagonal test. *)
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

Fixpoint nodes (t:tm Arrows.tree) :=
  match t with
  | var _ => 1
  | Arrows.lam a v => S (weight a + nodes v)
  | Arrows.app v w => S (nodes v + nodes w)
  end.

Fixpoint chain n :=
  match n with
  | 0 => @var Arrows.tree 0
  | S k => FlipBridge.delay atom (chain k)
  end.

Fixpoint raised d :=
  match d with
  | 0 => chain 22
  | S k => Arrows.lam atom (raised k)
  end.

Section Labels.
Variable bit : nat -> bool.

Lemma used t n rem : core_alpha n (body bit t) (body bit t)=(true,rem) ->
  nodes t+rem=n.
Proof.
  revert n rem. induction t as [i|a t ih|x ix y iy];intros [|n] rem h;try discriminate.
  - change ((i =? i,n)=(true,rem)) in h. injection h as _ <-. reflexivity.
  - rewrite !AtomProof.lambda in h. cbn [core_alpha] in h. rewrite FlipCap.size in h.
    destruct (Nat.leb_spec (weight a) n);[|discriminate].
    specialize (ih _ _ h). cbn [nodes]. lia.
  - change (body bit (Arrows.app ?x ?y)) with (EApp (body bit x) (body bit y)) in h.
    cbn [core_alpha] in h.
    destruct (core_alpha n (body bit x) (body bit x)) as [[|] k] eqn:l;[|discriminate].
    specialize (ix _ _ l). specialize (iy _ _ h). cbn [nodes]. lia.
Qed.

Lemma large d : 256<nodes (raised d).
Proof.
  induction d as [|d ih];[change (256<265);lia|].
  change (256<S (weight atom+nodes (raised d))). lia.
Qed.

Lemma miss d :
  core_alpha_eq (body bit (raised d)) (body bit (raised d))=false.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] k] eqn:h;[|reflexivity].
  pose proof (@used _ _ _ h). pose proof (large d). lia.
Qed.

Lemma chain_cost G n : nth_error G 0=Some atom ->
  analyze bit G (chain n)=(work n,returns atom).
Proof.
  intro head. induction n as [|n ih].
  - cbn [chain analyze]. now rewrite head.
  - cbn [chain]. rewrite (@FlipBridge.delay_infer bit _ _ _ _ ih),unit.
    destruct n;reflexivity.
Qed.

Lemma cost d G : (d=0 -> nth_error G 0=Some atom) ->
  analyze bit G (raised d)=(1,returns (tower d)).
Proof.
  revert G. induction d as [|d ih];intros G slot.
  - exact (@chain_cost G 22 (slot eq_refl)).
  - cbn [raised analyze]. rewrite (ih (atom::G) ltac:(reflexivity)). reflexivity.
Qed.

Lemma direct d : price bit (raised d) (raised d) (tower d)=d+3.
Proof.
  induction d as [|d ih];rewrite price_step,miss.
  - change (S (Nat.max 2 (Nat.max 0 (self bit atom)))=3). now rewrite unit.
  - change (S (Nat.max (self bit atom) (price bit (raised d) (raised d) (tower d)))=S d+3).
    rewrite unit,ih. lia.
Qed.

Definition intermediate d := FlipBridge.delay (tower d) (raised d).

Lemma off d : 2<=d -> price bit (raised d) (intermediate d) (tower d)=d+1.
Proof.
  intro le. pose proof (@tower_cost bit d ltac:(lia)) as cap.
  rewrite price_step.
  assert (different : core_alpha_eq (body bit (raised d)) (body bit (intermediate d))=false).
  { destruct d;[lia|reflexivity]. }
  rewrite different. assert (fee : fallback bit (tower d)=d).
  { unfold fallback. unfold self in cap. rewrite rightmost. lia. }
  destruct d;[lia|]. change (S (fallback bit (tower (S d)))=S d+1). lia.
Qed.

Theorem diagonal d : 2<=d ->
  witness bit [] (raised d) (intermediate d) (raised d) (tower d) (d+1).
Proof.
  intro room. pose proof (@tower_cost bit d ltac:(lia)) as cap.
  pose proof (@cost d [] ltac:(intro;lia)) as left.
  pose proof (@FlipBridge.delay_infer bit _ _ _ _ left) as middle.
  unfold witness. split;[exists 1;split;[exact left|lia]|].
  split;[eexists;split;[exact middle|lia]|]. split;[exists 1;split;[exact left|lia]|].
  rewrite direct,(@off d room),(reverse_price bit (intermediate d)),(@off d room).
  repeat split;lia.
Qed.

Theorem return_path f : 3<=f -> exists t u, gap bit [] t u t f.
Proof.
  intro le. pose (d:=f-1). exists (raised d),(intermediate d).
  replace f with (d+1) by (unfold d;lia). apply (to_gap (@diagonal d ltac:(unfold d;lia))).
Qed.

End Labels.

Print Assumptions used.
Print Assumptions large.
Print Assumptions miss.
Print Assumptions cost.
Print Assumptions direct.
Print Assumptions off.
Print Assumptions diagonal.
Print Assumptions return_path.
