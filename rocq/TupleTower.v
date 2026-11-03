(** Exact unit-terminated constructor tuples, SetModel/TupleTower.lean.
    The carrier and values are primitive sets, including the Prop squash. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Sigma Syntax Denotes Semantics HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module TupleTowers.
Module S := DependentPairs.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Inductive TeleS : nat -> Type :=
  | tele_nil : TeleS 0
  | tele_cons : forall n, V -> (V -> TeleS n) -> TeleS (S n).
Fixpoint FitsS {n} (t : TeleS n) (xs : list V) : Prop := match t,xs with
  | tele_nil,[] => True | tele_cons _ a b,x::xs => x ∈ a /\ FitsS (b x) xs | _,_ => False end.
Fixpoint towerSet w {n} (t : TeleS n) : V := match t with
  | tele_nil => S.unitSetAt C M w
  | tele_cons _ a b => S.sigmaSet C M w a (fun x => towerSet w (b x)) end.
Fixpoint mkTower (xs : list V) := match xs with [] => E | x::xs => P.kpair C x (mkTower xs) end.
Fixpoint projS i z := match i with 0 => P.sfst C M z | S i => projS i (P.ssnd C M z) end.
Fixpoint projList n z := match n with 0 => [] | S n => P.sfst C M z :: projList n (P.ssnd C M z) end.
Fixpoint BoundS w {n} (t : TeleS n) : Prop := match t with
  | tele_nil => True | tele_cons _ a b => a ∈ P.tg C M w /\ forall x, x ∈ a -> BoundS w (b x) end.
Fixpoint PropS {n} (t : TeleS n) : Prop := match t with
  | tele_nil => True | tele_cons _ a b => a ∈ P.prop C M /\ forall x, x ∈ a -> PropS (b x) end.
Lemma fitsS_length : forall n (t : TeleS n) xs, FitsS t xs -> length xs = n.
Proof. intros n t; induction t; intros [|x xs] hx; simpl in *; try contradiction; [reflexivity|f_equal; apply (H0 x); tauto]. Qed.
Lemma projList_length : forall n z, length (projList n z) = n.
Proof. induction n; intros; simpl; auto. Qed.
Lemma projList_mkTower : forall xs, projList (length xs) (mkTower xs) = xs.
Proof. induction xs; simpl; [reflexivity|rewrite (P.sfst_kpair M H),(P.ssnd_kpair M H),IHxs; reflexivity]. Qed.
Lemma projS_mkTower : forall xs i x, nth_error xs i = Some x -> projS i (mkTower xs) = x.
Proof.
  induction xs; intros [|i] x hx; simpl in *; try discriminate.
  - inversion hx; subst; apply (P.sfst_kpair M H).
  - rewrite (P.ssnd_kpair M H); apply IHxs; exact hx.
Qed.
Lemma projList_pt : forall n, projList n Pt = repeat Pt n.
Proof. induction n; simpl; [reflexivity|rewrite (S.sfst_pt C M H),(S.ssnd_pt C M H),IHn; reflexivity]. Qed.
Lemma projS_pt : forall i, projS i Pt = Pt.
Proof. induction i; simpl; [apply (S.sfst_pt C M H)|rewrite (S.ssnd_pt C M H); exact IHi]. Qed.
Lemma mkTower_inj : forall xs ys, mkTower xs = mkTower ys -> xs = ys.
Proof.
  induction xs; intros [|y ys] he; simpl in he; [reflexivity| | |].
  - exfalso; apply (P.kpair_ne_empty M H y (mkTower ys)); symmetry; exact he.
  - exfalso; exact (P.kpair_ne_empty M H a (mkTower xs) he).
  - apply (P.kpair_inj H) in he as [-> he]; f_equal; apply IHxs; exact he.
Qed.
Lemma mkTower_mem : forall w n (t : TeleS n) xs, w <> 0 -> FitsS t xs -> mkTower xs ∈ towerSet w t.
Proof.
  intros w n t; induction t; intros [|x xs] hw hx; simpl in *; try contradiction.
  - destruct w; [contradiction|exact (S.unitAt_mem_unitSetAt C M H (S w))].
  - apply (S.spair_mem C M H); [exact hw|tauto|apply H0; tauto].
Qed.
Lemma pt_mem_tower : forall n (t : TeleS n) xs, FitsS t xs -> Pt ∈ towerSet 0 t.
Proof.
  intros n t; induction t; intros [|x xs] hx; simpl in *; try contradiction.
  - exact (S.unitAt_mem_unitSetAt C M H 0).
  - apply (S.pt_mem_sigma C M H v (fun x => towerSet 0 (t x)) x Pt); [tauto|apply (H0 x xs); tauto].
Qed.
Theorem towerSet_elim : forall w n (t : TeleS n) z,
  w <> 0 -> z ∈ towerSet w t -> FitsS t (projList n z) /\ z = mkTower (projList n z).
Proof.
  intros w n t; induction t; intros z hw hz; simpl in *.
  - apply (S.mem_unitSetAt C M H) in hz; destruct w; [contradiction|]; subst z; auto.
  - apply (S.mem_sigma_elim C M H) in hz as [x [y [hx [hy [_ he]]]]]; rewrite (he hw).
    simpl; rewrite (P.sfst_kpair M H),(P.ssnd_kpair M H).
    destruct (H0 x y hw hy) as [hf ht]; split; [auto|unfold S.spair; f_equal; exact ht].
Qed.
Theorem towerSet_zero_elim : forall n (t : TeleS n) z,
  z ∈ towerSet 0 t -> z = Pt /\ exists xs, FitsS t xs.
Proof.
  intros n t; induction t; intros z hz; simpl in *.
  - split; [exact (proj1 (S.mem_unitSetAt C M H 0 z) hz)|exists []; exact I].
  - apply (S.mem_sigma_elim C M H 0 v (fun x => towerSet 0 (t x)) z) in hz as [x [y [hx [hy [he _]]]]].
    split; [exact (he eq_refl)|]. destruct (H0 x y hy) as [_ [xs hf]]; exists (x::xs); auto.
Qed.
Lemma towerSet_zero_prop : forall n (t : TeleS n), towerSet 0 t ∈ P.prop C M.
Proof. intros n t; destruct t; [apply (S.unitSetAt_mem_typeU C M H)|apply (S.truthValue_prop C M H)]. Qed.
Lemma towerSet_mem_typeU : forall w n (t : TeleS n), BoundS w t -> towerSet w t ∈ typeU w.
Proof.
  intros w n t; induction t; intros hb; simpl in *.
  - apply (S.unitSetAt_mem_typeU C M H).
  - pose proof (S.sigma_mem_typeU_tg C M H w w v (fun x => towerSet w (t x)) (proj1 hb)
      (fun x hx => @mem_univ_of_mem_typeU V ST w _ (H0 x (proj2 hb x hx)))) as ht.
    rewrite Nat.max_id in ht; exact ht.
Qed.
Definition tupW w xs := match w with 0 => Pt | S _ => mkTower xs end.
Lemma tupW_mem : forall w n (t : TeleS n) xs, FitsS t xs -> tupW w xs ∈ towerSet w t.
Proof. intros [|w] n t xs hf; [eapply pt_mem_tower; eauto|apply mkTower_mem; [discriminate|exact hf]]. Qed.
Lemma towerSet_members : forall w n (t : TeleS n) z,
  z ∈ towerSet w t <-> exists xs, FitsS t xs /\ z = tupW w xs.
Proof.
  intros [|w] n t z; split.
  - intros hz; destruct (towerSet_zero_elim n t z hz) as [he [xs hf]]; exists xs; auto.
  - intros [xs [hf ->]]; apply tupW_mem; exact hf.
  - intros hz; destruct (towerSet_elim (S w) n t z ltac:(discriminate) hz) as [hf he]; eauto.
  - intros [xs [hf ->]]; apply tupW_mem; exact hf.
Qed.

Section ExprFields.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Fixpoint teleOfFields rho fs : TeleS (length fs) := match fs with
  | [] => tele_nil
  | f::fs => tele_cons (length fs) (interp cval env phi rho f) (fun x => teleOfFields (push x rho) fs) end.
Lemma fitsS_fields : forall fs rho xs,
  FitsS (teleOfFields rho fs) xs <-> HoleMonotonicity.SpineFit cval env phi rho fs xs.
Proof. induction fs; intros rho [|x xs]; simpl; try tauto; rewrite IHfs; tauto. Qed.
Theorem fields_tower_mono : forall fs r w,
  HoleMonotonicity.TeleMonoOn cval env phi r fs -> forall rho rho', r rho rho' ->
  Families.Subset C (towerSet w (teleOfFields rho fs)) (towerSet w (teleOfFields rho' fs)).
Proof.
  intros fs r w hm rho rho' hr z hz; apply towerSet_members in hz as [xs [hf ->]].
  apply tupW_mem; apply fitsS_fields; eapply HoleMonotonicity.spineFit_mono;
    [exact hm|exact hr|apply fitsS_fields; exact hf].
Qed.
End ExprFields.
End Derived.
End TupleTowers.
Print Assumptions TupleTowers.towerSet_members.
Print Assumptions TupleTowers.fields_tower_mono.
