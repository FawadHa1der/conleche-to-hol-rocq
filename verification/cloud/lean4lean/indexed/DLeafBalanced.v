(** Pair each hidden choice with its complement. Thus even the
    number of nodes of the actual executable term stays fixed
    while the unobserved true endpoints encode the whole word. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LimitGate BodyChecks ShapeBase DLeafBase DLeafDecl DLeafExact
  MotiveDeclHistory.

From Joint Require MotiveDeclFuture MotiveDeclOpaque TwinTyped.

From Joint Require Import DLeafAlgebra DLeafPattern DLeafFamily DLeafTyping.

From Joint Require Import DLeafTrace.
From Joint Require ShapeHistoryWords.

From Joint Require Import DLeafWords.

Fixpoint weave (w:list bool) :=
  match w with [] => [] | b::xs => b::negb b::weave xs end.
Definition family_of w := layout (weave w).

Lemma twice w : length (weave w) = 2 * length w.
Proof. induction w;cbn [weave length];lia. Qed.

Lemma inject w z : weave w = weave z -> w = z.
Proof.
  revert z. induction w as [|b w ih];intros [|d z];cbn [weave];try discriminate;[auto|].
  intro h. injection h as -> _ same. now rewrite (ih z same).
Qed.

Fixpoint nodes (e:expr) : nat :=
  match e with
  | EApp f a | ELam _ _ f a | EPi _ _ f a => 1 + nodes f + nodes a
  | ELet _ a b t _ => 1 + nodes a + nodes b + nodes t
  | EMData t | EProj _ _ t => S (nodes t)
  | _ => 1
  end.

Lemma live_cost w p : nodes (raw (family_of w) p) = 40 * length w + 25.
Proof.
  unfold family_of. revert p. induction w as [|b w ih];intro p;[reflexivity|].
  destruct b;cbn [length weave layout raw nodes cell DLeafBase.pi
    ShapeBase.fibre SwitchKey.tag_type SwitchKey.branch_index LimitGate.selector negb];rewrite ih;lia.
Qed.

Lemma closed_cost w : nodes (emit (target w)) = 26 * length w + 25.
Proof.
  induction w as [|b w ih];[reflexivity|].
  destruct b;cbn [length target emit nodes DLeafBase.closed cell DLeafBase.pi
    SwitchKey.tag_type SwitchKey.branch_index LimitGate.selector];rewrite ih;lia.
Qed.

Lemma arm_cost w b :
  nodes (arm (family_of w) b) = 52 * length w + 27.
Proof.
  unfold family_of. rewrite emits. cbn [SwitchKey.lam nodes]. rewrite closed_cost.
  unfold output. destruct b;unfold zeros;rewrite ?repeat_length,twice;lia.
Qed.

Theorem fixed_size w b k j :
  nodes (gate (family_of w) k b j b) =
  184 * length w + nodes (gate (family_of []) k b j b).
Proof.
  unfold gate,TwinStep.call,family.
  cbn [nodes SwitchKey.lam raw DLeafBase.pi length].
  rewrite !arm_cost,!live_cost. cbn [length]. lia.
Qed.

Definition common_header n := zeros (2*n).
Definition proposed n w := sample [] (common_header n) false (weave w).
Definition pool n := map (proposed n) (ShapeHistoryWords.words n).

Theorem one_observation n :
  length (pool n) = 2^n /\ NoDup (map scan (pool n)) /\
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
  forall w, length w = n ->
    reaches (proposed n w) F /\
    rebuild (proposed n w) = Some F /\
    forall ps g f, whnf f ds ps g (gate (family_of w) 0 false 0 false) =
      NestedCore.timed 3 f (SwitchKey.lam (emit (target (common_header n))) (EBVar 0)).
Proof.
  split;[unfold pool;now rewrite length_map,ShapeHistoryWords.count|].
  split.
  - unfold pool. rewrite map_map. apply ShapeHistoryWords.separate.
    intros w z same. apply inject,layout_unique.
    exact (@scan_pattern [] [] _ _ _ _ _ _ _ _ _ _ _ eq_refl same).
  - destruct (ambiguity (2*n)) as [_ [F [wf [sound all]]]].
    exists F. refine (conj wf (conj sound _)). intros w len.
    destruct (all (weave w) false ltac:(now rewrite twice,len)) as [reb [_ [_ good]]].
    refine (conj (proj2 good (or_introl eq_refl)) (conj reb _)).
    intros ps g f. unfold family_of. rewrite ambient,emits.
    unfold output. now rewrite twice,len.
Qed.

Theorem other_observation w z :
  (forall f ps g, whnf f ds ps g (gate (family_of w) 0 true 0 true) =
                  whnf f ds ps g (gate (family_of z) 0 true 0 true)) <-> w = z.
Proof.
  unfold family_of. rewrite whnf_agrees. split;[apply inject|now intros ->].
Qed.

Print Assumptions twice.
Print Assumptions inject.
Print Assumptions live_cost.
Print Assumptions closed_cost.
Print Assumptions arm_cost.
Print Assumptions fixed_size.
Print Assumptions one_observation.
Print Assumptions other_observation.
