(** Full reflection of product trees in a shared block missing cut zero.
    Even a path through arbitrary types gives a single sorted equality.
    The product conclusion compares both bodies in the LEFT context. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratChain StrengthClosed Spectrum ConstantGraph FibreBound
  MultiDecl FlexDecl SharedDecl SharedGraph SharedLevel SharedSearch SharedSpectrum
  ProductCode ProductReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition model ls u := U 0 (shift (vlevel_eval ls u)).
Lemma ext ls u v : vlevel_equiv u v -> model ls u = model ls v.
Proof. intro eq. unfold model. now rewrite eq. Qed.

Lemma gap_sort : El (U 0 2) (U 0 0).
Proof.
  split.
  - intros [|s|F z] h;try contradiction.
    + discriminate.
    + destruct h as [[_ ->]|[bad _]];[right;split;[lia|constructor;constructor]|lia].
  - intros [|s|F z] t h _ le;try contradiction;now inversion le.
Qed.

Lemma hierarchy ls : Graph.Hierarchy (model ls).
Proof.
  constructor.
  - intro u. unfold model. cbn [vlevel_eval].
    destruct (vlevel_eval ls u) as [|i];[exact gap_sort|exact (u_sort 0 (S (S i)))].
  - intros u t e. rewrite (ext ls e). apply eqv_refl.
  - intros u t A B. unfold model. cbn [vlevel_eval]. rewrite shift_imax.
    exact (@u_pi 0 (shift (vlevel_eval ls u)) (shift (vlevel_eval ls t)) A B).
  - intros A x y. exact (@u_thin 0 0 A x y (le_n 0)).
Qed.

Lemma idle J rs : ~ crosses J rs 0 ->
  forall ls n v, In (n,v) rs -> follows (model ls) (J n) v.
Proof.
  intros no ls n v m us.
  destruct (Nat.lt_ge_cases 0 (vlevel_eval ls (vlevel_inst us (J n)))) as [hi|lo].
  - left. unfold model. apply observes_cut. destruct (vlevel_eval ls (vlevel_inst us (J n)));cbn;lia.
  - right. intros A x y. unfold model. apply u_thin.
    assert (bound : vlevel_eval ls (vlevel_inst us v) <= 0).
    { rewrite vlevel_inst_eval in lo |- *. apply Nat.nlt_ge. intro t.
    apply no. exists n,v,(map (vlevel_eval ls) us). split; [exact m|now split]. }
    destruct (vlevel_eval ls (vlevel_inst us v));cbn;lia.
Qed.

(** This direction is independent of the shared theory. *)
Lemma build E W A B : VEnvWF E -> same A B -> forall G,
  VIsType E W G A -> vlevelWF W A -> vlevelWF W B -> SortedEq E W G A B.
Proof.
  intros wf h. induction h;intros G ty l r.
  - exact ty.
  - exists (VLSucc u). exact (@VDF_sortDF E W G u v l r H).
  - destruct (VIsType_forallE_inv wf ty) as [x y].
    destruct (IHh1 _ x (proj1 l) (proj1 r)) as [u a].
    destruct (IHh2 _ y (proj2 l) (proj2 r)) as [v b].
    exists (VLIMax u v). exact (VDF_forallEDF a b).
Qed.

Lemma endpoints E W G A B : VEnvWF E -> VCtxWF E W G -> cast_path E W G A B ->
  VIsType E W G A /\ vlevelWF W A /\ vlevelWF W B.
Proof.
  intros wf ctx h. induction h as [A B u e|A B C _ ih _ jh].
  - split; [exists u;exact (VIsDefEq_refl_l e)|].
    destruct (VIsDefEq_levelWF e (VCtxWF_levelWF wf ctx)) as [x [y _]]. auto.
  - tauto.
Qed.

Section Block.
Context {J:SharedDecl.ranks} {K:width} {rs:list entry} (ok:valid J K rs)
  (no:~ at_number (world J K rs) 1).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).
Let constants ls := @image (model ls) J K rs.

Lemma misses : ~ crosses J rs 0.
Proof.
  intro h. apply no. apply (rank_exact ok). intros i lt. replace i with 0 by lia. exact h.
Qed.

Lemma path_tests W G A B : cast_path E W G A B -> tests constants G A G B.
Proof.
  intros path ls f.
  destruct (@palette ls (constants ls) G f) as [s [good col]].
  exists s,s. split;[exact col|]. split;[exact col|].
  assert (e : eqv (graph constants ls s A) (graph constants ls s B)).
  { induction path as [A B u e|A B C _ ih _ jh].
    - exact (proj1 (@ConstantGraph.sound (model ls) (constants ls) E W G A B
        (VSort u) (hierarchy ls) (@signatures _ J K rs ok (ext ls))
        (@rules _ J K rs ok (idle misses ls)) e s good)).
    - exact (eqv_trans ih jh). }
  intro z. exact (e (ty z)).
Qed.

Theorem structure W G A B : tree G A -> tree G B ->
  cast_path E W G A B -> same A B.
Proof.
  intros a b h. exact (ProductReflect.reflect a b (path_tests h)).
Qed.

Theorem exact_path W G A B : VCtxWF E W G -> tree G A -> tree G B ->
  VIsType E W G A -> vlevelWF W B ->
  (cast_path E W G A B <-> same A B).
Proof.
  intros ctx a b t levels. split;[exact (structure a b)|].
  intro eq. destruct t as [u ta].
  destruct (build wf eq (ex_intro _ u ta)
    (proj1 (VIsDefEq_levelWF ta (VCtxWF_levelWF wf ctx))) levels) as [v e].
  exact (cast_edge e).
Qed.

Theorem compress W G A B : VCtxWF E W G -> tree G A -> tree G B ->
  cast_path E W G A B -> SortedEq E W G A B.
Proof.
  intros ctx a b p. destruct (endpoints wf ctx p) as [t [x y]].
  exact (build wf (structure a b p) t x y).
Qed.

Theorem cancel W G A B P Q :
  VCtxWF E W G -> tree G (VForallE A B) -> tree G (VForallE P Q) ->
  cast_path E W G (VForallE A B) (VForallE P Q) ->
  SortedEq E W G A P /\ SortedEq E W (A::G) B Q.
Proof.
  intros ctx a b p. destruct (endpoints wf ctx p) as [t [x y]].
  destruct (VIsType_forallE_inv wf t) as [ta tb].
  pose proof (structure a b p) as shape. inversion shape;subst. split.
  - eapply build;[exact wf|eassumption|exact ta|exact (proj1 x)|exact (proj1 y)].
  - eapply build;[exact wf|eassumption|exact tb|exact (proj2 x)|exact (proj2 y)].
Qed.
End Block.

Print Assumptions gap_sort.
Print Assumptions ext.
Print Assumptions hierarchy.
Print Assumptions idle.
Print Assumptions build.
Print Assumptions endpoints.
Print Assumptions misses.
Print Assumptions path_tests.
Print Assumptions structure.
Print Assumptions exact_path.
Print Assumptions compress.
Print Assumptions cancel.
