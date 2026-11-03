(** Bulk substitution's exact source recursion, implemented with a structural
    bound on replacement-prefix descent. The bound is the replacement count;
    the checked equation below proves that no artificial cutoff changes it. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax.
Import ListNotations.
Unset Implicit Arguments.
Module ListInstantiation.
Fixpoint walk (replace : nat -> nat -> Expr) count e d : Expr := match e with
  | EBVar j => if j <? d then EBVar j else
      if j-d <? count then replace (j-d) d else EBVar (j-count)
  | EApp f a => EApp (walk replace count f d) (walk replace count a d)
  | ELam ty b => ELam (walk replace count ty d) (walk replace count b (S d))
  | EForall ty b => EForall (walk replace count ty d) (walk replace count b (S d))
  | ELet ty v b => ELet (walk replace count ty d) (walk replace count v d) (walk replace count b (S d))
  | EProj s i e => EProj s i (walk replace count e d)
  | _ => e end.
Fixpoint bounded fuel vs e d := match fuel with
  | 0 => e
  | S fuel => walk (fun k d => bounded fuel (firstn k vs) (nth k vs (EBVar 0)) d) (length vs) e d end.
Definition instantiateList e vs d := bounded (length vs) vs e d.
Lemma walk_zero : forall replace e d, walk replace 0 e d = e.
Proof.
  intros replace e; induction e; intro d; simpl; try reflexivity;
    try (f_equal; auto).
  destruct (n <? d); [reflexivity|now rewrite Nat.sub_0_r].
Qed.
Lemma bounded_nil : forall fuel e d, bounded fuel [] e d = e.
Proof. intros [|fuel]; intros; [reflexivity|apply walk_zero]. Qed.
Lemma walk_ext : forall n f g e d,
  (forall k d, k<n -> f k d = g k d) -> walk f n e d = walk g n e d.
Proof.
  intros n f g e; induction e; intros d he; simpl; try reflexivity;
    try (f_equal; auto).
  destruct (n0 <? d); [reflexivity|]. destruct (n0-d <? n) eqn:hk; [apply he; now apply Nat.ltb_lt|reflexivity].
Qed.
Theorem bounded_stable : forall f g vs e d,
  length vs <= f -> length vs <= g -> bounded f vs e d = bounded g vs e d.
Proof.
  induction f as [|f ih]; intros g vs e d hf hg.
  - destruct vs; [rewrite !bounded_nil; reflexivity|simpl in hf; lia].
  - destruct g as [|g].
    + destruct vs; [rewrite !bounded_nil; reflexivity|simpl in hg; lia].
    + cbn [bounded]; apply walk_ext; intros k d' hk; apply ih;
        rewrite length_firstn; lia.
Qed.
Theorem instantiateList_equation : forall e vs d,
  instantiateList e vs d =
  walk (fun k d => instantiateList (nth k vs (EBVar 0)) (firstn k vs) d) (length vs) e d.
Proof.
  intros e [|v vs] d.
  - cbn [instantiateList bounded length]; symmetry; apply walk_zero.
  - unfold instantiateList at 1; cbn [length bounded]; apply walk_ext; intros k d' hk.
    unfold instantiateList; apply bounded_stable; [rewrite length_firstn; simpl in *; lia|lia].
Qed.
Theorem instantiateList_nil : forall e d, instantiateList e [] d = e.
Proof. reflexivity. Qed.
Theorem instantiateList_bvar : forall j vs d,
  instantiateList (EBVar j) vs d =
  if j <? d then EBVar j else if j-d <? length vs then
    instantiateList (nth (j-d) vs (EBVar 0)) (firstn (j-d) vs) d else EBVar (j-length vs).
Proof. intros; rewrite instantiateList_equation at 1; reflexivity. Qed.
Theorem instantiateList_app : forall f a vs d,
  instantiateList (EApp f a) vs d = EApp (instantiateList f vs d) (instantiateList a vs d).
Proof. intros; rewrite !instantiateList_equation; reflexivity. Qed.
Theorem instantiateList_lam : forall A b vs d,
  instantiateList (ELam A b) vs d = ELam (instantiateList A vs d) (instantiateList b vs (S d)).
Proof. intros; rewrite !instantiateList_equation; reflexivity. Qed.
Example earlier_replacement_revisited :
  instantiateList (EBVar 1) [EConst natZeroName [];EBVar 0] 0 = EConst natZeroName [].
Proof. reflexivity. Qed.
Example fvar_annotation_is_leaf : forall d ty vs,
  instantiateList (EFVar d ty) vs 0 = EFVar d ty.
Proof. intros; rewrite instantiateList_equation; reflexivity. Qed.
End ListInstantiation.
Print Assumptions ListInstantiation.instantiateList_equation.
