(** A family can mark any subset of leaves for substitution of
    the computed index. Literal leaves retain their own bits.
    Quantification can be nested and can bind whole subtrees. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample ShapeBase DLeafBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MotiveDecl.
From Joint Require Import DLeafDecl DLeafExact.
From Joint Require DecisionRigid.

From Joint Require TwinSpectrumOpen ShapeDecl ShapeDeclExact MotiveDeclExact.

From Joint Require Import DLeafAlgebra.

Inductive pattern :=
| live
| literal (b:bool)
| bind_cell (a:pattern)
| product (a b:pattern).

Fixpoint instantiate (t:pattern) (b:bool) : formula :=
  match t with
  | live => point b
  | literal d => point d
  | bind_cell a => quantify (instantiate a b)
  | product l r => arrow (instantiate l b) (instantiate r b)
  end.

Fixpoint raw (t:pattern) (p:nat) : expr :=
  match t with
  | live => ShapeBase.fibre (EBVar p)
  | literal d => tag_type d
  | bind_cell a => cell (raw a p) (raw a (S p))
  | product l r => DLeafBase.pi (raw l p) (raw r (S p))
  end.

Fixpoint view (t:pattern) (p:nat) : VExpr :=
  match t with
  | live => H (VBVar p)
  | literal d => DecisionChurch.fibre d
  | bind_cell a => cell_type (view a p) (view a (S p))
  | product l r => VForallE (view l p) (view r (S p))
  end.

Fixpoint emit (t:formula) : expr :=
  match t with
  | point d => tag_type d
  | quantify a => DLeafBase.closed (emit a)
  | arrow l r => DLeafBase.pi (emit l) (emit r)
  end.

Lemma readable t p : read [] (S p) (raw t p) = Some (view t p).
Proof.
  revert p. induction t as [|b|a ia|a ia c ic];intro p.
  - cbn [raw ShapeBase.fibre read].
    rewrite (proj2 (Nat.ltb_lt p (S p)) (Nat.lt_succ_diag_r p)). reflexivity.
  - destruct b;reflexivity.
  - cbn [raw cell DLeafBase.pi read]. now rewrite !ia.
  - cbn [raw DLeafBase.pi read]. now rewrite ia,ic.
Qed.

Lemma emitted t p : read [] p (emit t) = Some (denote t).
Proof.
  revert p. induction t as [b|a ia|a ia c ic];intro p.
  - destruct b;reflexivity.
  - cbn [emit DLeafBase.closed cell DLeafBase.pi read]. now rewrite !ia.
  - cbn [emit DLeafBase.pi read]. now rewrite ia,ic.
Qed.

Lemma shift t p q : q <= p -> vliftN 1 q (view t p) = view t (S p).
Proof.
  revert p q. induction t as [|b|a ia|a ia c ic];intros p q le.
  - cbn [view H vliftN]. unfold vliftVar. rewrite (proj2 (Nat.ltb_ge p q) le). reflexivity.
  - destruct b;reflexivity.
  - cbn [view cell_type vliftN]. rewrite !ia by lia. reflexivity.
  - cbn [view vliftN]. rewrite ia,ic by lia. reflexivity.
Qed.

Lemma specialize t b p :
  vinst (view t p) (TwinTyped.tag b v) p = denote (instantiate t b).
Proof.
  revert p. induction t as [|d|a ia|a ia c ic];intro p.
  - cbn [view H vinst]. unfold vinstVar.
    rewrite Nat.ltb_irrefl,Nat.eqb_refl. destruct b;reflexivity.
  - destruct d;reflexivity.
  - cbn [view cell_type vinst]. now rewrite !ia.
  - cbn [view vinst]. now rewrite ia,ic.
Qed.

Lemma fixed t e p : vinst (denote t) e p = denote t.
Proof.
  revert p. induction t as [d|a ia|a ia c ic];intro p.
  - destruct d;reflexivity.
  - cbn [denote cell_type vinst]. now rewrite !ia.
  - cbn [denote vinst]. now rewrite ia,ic.
Qed.

Lemma beta t b p y :
  subst_many p [y;branch_index b] (raw t (S p)) = emit (instantiate t b).
Proof.
  revert p. induction t as [|d|a ia|a ia c ic];intro p.
  - cbn [raw ShapeBase.fibre subst_many].
    rewrite (proj2 (Nat.ltb_ge (S p) p) ltac:(lia)),Nat.sub_succ_l by lia.
    rewrite Nat.sub_diag. destruct p,b;reflexivity.
  - destruct d;reflexivity.
  - cbn [raw cell DLeafBase.pi subst_many].
    rewrite !ia. reflexivity.
  - cbn [raw DLeafBase.pi subst_many]. now rewrite ia,ic.
Qed.

(** The two endpoint observations recover the entire pattern.
    Neither endpoint individually distinguishes all literals from live leaves. *)
Theorem reconstruct t u :
  instantiate t true = instantiate u true ->
  instantiate t false = instantiate u false -> t = u.
Proof.
  revert u. induction t as [|b|a ia|a ia c ic];intros [|d|x|x y];
    cbn [instantiate];intros left right;try discriminate;try congruence.
  - f_equal. apply ia;congruence.
  - f_equal;[apply ia|apply ic];congruence.
Qed.

Print Assumptions readable.
Print Assumptions emitted.
Print Assumptions shift.
Print Assumptions specialize.
Print Assumptions fixed.
Print Assumptions beta.
Print Assumptions reconstruct.
