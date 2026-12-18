From Stdlib Require Import NArith.
(** A valid family exhibiting the cost of occurrence-by-occurrence
    erasure. Each declaration is a proposition. Its declared type
    reduces to Prop after consuming two copies of its predecessor.
    The syntactic dependencies are real, even though the result of
    these applications does not depend on either argument. *)
From Joint Require Export StratPackLower.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Repeated.
Definition prop := VSort VLZero.
Definition ty := VSort (VLSucc VLZero).
Fixpoint label (n : nat) := match n with
  | 0 => NameAnon
  | S i => NameNum (label i) 0%N
  end.
Definition atLevel i := VConst (label i) [].
Definition twice i := VApp (VApp (VLam prop (VLam prop prop)) (atLevel i)) (atLevel i).
Definition declared i := match i with 0 => prop | S j => twice j end.
Definition entry i := Build_VConstVal (Build_VConstant 0 (declared i)) (label i).
Fixpoint chain i :=
  VDAxiom (entry i) :: match i with 0 => [] | S j => chain j end.

Lemma label_inj n m : label n = label m -> n = m.
Proof.
  revert m. induction n; intros [|m]; cbn; intro e; try discriminate; [reflexivity|].
  now injection e as k; apply f_equal, IHn.
Qed.

Lemma twice_reduces {E i} :
  VHasType E 0 [] (atLevel i) prop ->
  VIsDefEq E 0 [] (twice i) prop ty.
Proof.
  intros t.
  pose proof (@VHasType_sort E 0 [prop;prop] VLZero I) as h.
  pose proof (@VHasType_sort E 0 [prop] VLZero I) as p.
  exact (VDF_trans (VDF_appDF (VDF_beta (VHasType_lam p h) t) t) (VDF_beta p t)).
Qed.

Definition ready E i :=
  PureHistory E (chain i) /\ VHasType E 0 [] (atLevel i) prop /\
  (forall j, i < j -> venv_constants E (label j) = None).

Lemma first_ready : exists E, ready E 0.
Proof.
  set (ci := vcv_const (entry 0)).
  destruct (@venv_add_const_eq_none venv_empty (label 0) ci eq_refl) as [E add].
  exists E. split.
  - exact (@ph_axiom _ _ (entry 0) E ph_empty
      (conj (ex_intro (fun u => VHasType venv_empty 0 [] prop (VSort u)) (VLSucc VLZero) (VHasType_sort venv_empty 0 [] VLZero I)) I) add).
  - split.
    + exact (@VHasType_const E 0 [] (label 0) ci []
        (venv_add_const_lookup_self _ _ _ add) (Forall_nil _) eq_refl).
    + intros j lt. rewrite (venv_add_const_lookup_other (m:=label j) add
        ltac:(intro eq;apply label_inj in eq;lia)). reflexivity.
Qed.

Lemma next_ready {E i} : ready E i -> exists F, ready F (S i).
Proof.
  intros [tr [typed fresh]].
  set (ci := vcv_const (entry (S i))).
  destruct (venv_add_const_eq_none ci (fresh (S i) ltac:(lia))) as [F add].
  pose proof (twice_reduces typed) as red.
  exists F. split.
  - exact (@ph_axiom E _ (entry (S i)) F tr
      (conj (ex_intro (fun u => VHasType E 0 [] (twice i) (VSort u)) (VLSucc VLZero) (VIsDefEq_refl_l red)) (conj (conj (conj I (conj I I)) I) I)) add).
  - split.
    + pose proof (@VHasType_const F 0 [] (label (S i)) ci []
        (venv_add_const_lookup_self _ _ _ add) (Forall_nil _) eq_refl) as h.
      exact (VDF_defeqDF (VEnvOrdered_preserve_VIsDefEq
        (venv_add_const_ordered _ _ _ add) red) h).
    + intros j lt. rewrite (venv_add_const_lookup_other (m:=label j) add
        ltac:(intro eq;apply label_inj in eq;lia)). apply fresh. lia.
Qed.

Theorem chain_ready i : exists E, ready E i.
Proof.
  induction i as [|i [E h]]; [exact first_ready|exact (next_ready h)].
Qed.

Lemma erase_other c d f k x :
  c <> d -> expr_c_levels d (erase_c c f k x) = expr_c_levels d x.
Proof.
  intros ne. revert k. induction x as [| |m ls| | |]; intro k;
    cbn [expr_c_levels erase_c]; try reflexivity.
  - destruct (name_eqb m c) eqn:mc; [|reflexivity].
    destruct (name_eqb m d) eqn:md; [|reflexivity].
    apply name_eqb_eq in mc. apply name_eqb_eq in md. congruence.
  - now rewrite IHx1, IHx2.
  - now rewrite IHx1, IHx2.
  - now rewrite IHx1, IHx2.
Qed.

Lemma erase_other_ctx c d f G :
  c <> d -> ctx_c_levels d (erase_c_ctx c f G) = ctx_c_levels d G.
Proof.
  intro ne. unfold ctx_c_levels. induction G; [reflexivity|].
  cbn [erase_c_ctx flat_map]. rewrite erase_other by exact ne. now rewrite IHG.
Qed.

Print Assumptions chain_ready.
Print Assumptions erase_other_ctx.
End Repeated.
