(** The twelve depth-zero samples for three parameters plus three
    ordered full supports. A table closed under max and imax covers
    every scoped level of depth zero, independent of syntax size. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel RayMinimum AdaptiveSupport.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition points := samples 3 0 ++ [[3;2;1];[3;1;2];[1;3;2]].
Definition column e := map (fun xs => vlevel_eval xs e) points.
Definition columns : list (list nat) :=
  [[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];
   [0;0;0;0;2;2;1;2;1;2;1;1;3;3;1];
   [0;2;2;1;0;0;0;1;2;1;2;1;2;1;3];
   [2;0;1;2;0;1;2;0;0;1;1;2;1;2;2];
   [0;2;2;1;2;2;1;2;2;2;2;1;3;3;3];
   [0;0;0;0;2;2;1;2;2;2;2;1;3;3;3];
   [0;2;2;1;0;0;0;2;2;2;2;1;3;3;3];
   [2;0;1;2;2;2;2;2;1;2;1;2;3;3;2];
   [0;0;0;0;2;2;2;2;1;2;1;2;3;3;2];
   [2;0;1;2;0;2;2;0;0;2;1;2;3;3;2];
   [2;2;2;2;0;1;2;1;2;1;2;2;2;2;3];
   [0;2;2;2;0;0;0;1;2;1;2;2;2;2;3];
   [2;0;2;2;0;1;2;0;0;1;2;2;2;2;3];
   [2;2;2;2;2;2;2;2;2;2;2;2;3;3;3];
   [0;2;2;2;0;0;0;2;2;2;2;2;3;3;3];
   [2;0;2;2;2;2;2;2;2;2;2;2;3;3;3];
   [0;2;2;1;2;2;2;2;2;2;2;2;3;3;3];
   [0;2;2;1;0;0;0;2;2;2;2;2;3;3;3];
   [0;0;0;0;2;2;2;2;2;2;2;2;3;3;3];
   [2;2;2;2;0;2;2;1;2;2;2;2;3;3;3];
   [0;2;2;2;0;0;0;1;2;2;2;2;3;3;3];
   [2;0;2;2;0;2;2;0;0;2;2;2;3;3;3];
   [0;2;2;2;2;2;2;2;2;2;2;2;3;3;3];
   [2;0;1;2;2;2;2;2;2;2;2;2;3;3;3];
   [2;0;1;2;0;2;2;0;0;2;2;2;3;3;3];
   [2;2;2;2;0;1;2;2;2;2;2;2;3;3;3];
   [2;0;2;2;0;1;2;0;0;2;2;2;3;3;3];
   [2;2;2;2;0;1;2;1;2;2;2;2;3;3;3];
   [2;2;2;2;0;2;2;2;2;2;2;2;3;3;3];
   [0;2;2;2;2;2;1;2;2;2;2;2;3;3;3];
   [0;2;2;1;2;2;1;2;2;2;2;2;3;3;3];
   [0;0;0;0;2;2;1;2;2;2;2;2;3;3;3];
   [2;0;2;2;2;2;2;2;1;2;2;2;3;3;3];
   [2;0;1;2;2;2;2;2;1;2;2;2;3;3;3];
   [0;0;0;0;2;2;2;2;1;2;2;2;3;3;3]].

Fixpoint pair (f:nat -> nat -> nat) (x y:list nat) :=
  match x,y with
  | a::xs,b::ys => f a b :: pair f xs ys
  | _,_ => []
  end.

Fixpoint same (x y:list nat) :=
  match x,y with
  | [],[] => true
  | a::xs,b::ys => (a =? b) && same xs ys
  | _,_ => false
  end.

Lemma same_exact x y : same x y = true <-> x = y.
Proof.
  revert y. induction x as [|a xs ih];intros [|b ys];cbn;try (split;congruence).
  rewrite andb_true_iff,Nat.eqb_eq,ih. split;[intros [-> ->];reflexivity|intros [= -> ->];auto].
Qed.

Definition closed := forallb (fun x => forallb (fun y =>
   existsb (same (pair Nat.max x y)) columns &&
   existsb (same (pair vlevel_imax_nat x y)) columns) columns) columns.

Lemma table : closed = true.
Proof. vm_compute. reflexivity. Qed.

Lemma combine_columns x y : In x columns -> In y columns ->
  In (pair Nat.max x y) columns /\ In (pair vlevel_imax_nat x y) columns.
Proof.
  intros a b. pose proof table as ok. unfold closed in ok.
  rewrite forallb_forall in ok. specialize (ok x a).
  rewrite forallb_forall in ok. specialize (ok y b).
  rewrite andb_true_iff,!existsb_exists in ok.
  destruct ok as [[m [p q]] [n [r s]]]. now rewrite (proj1 (same_exact _ _) q),(proj1 (same_exact _ _) s).
Qed.

Lemma build u v :
  column (VLMax u v) = pair Nat.max (column u) (column v) /\
  column (VLIMax u v) = pair vlevel_imax_nat (column u) (column v).
Proof. split;reflexivity. Qed.

Theorem covered e : admitted 3 e -> In (column e) columns.
Proof.
  unfold admitted. induction e as [|u ih|u ih v jh|u ih v jh|i];
    cbn [vlevel_wf depth]; intros [wf dep].
  - left. reflexivity.
  - lia.
  - apply Nat.max_lub_iff in dep as [dl dr]. rewrite (proj1 (build u v)). exact (proj1 (combine_columns
      (ih (conj (proj1 wf) dl)) (jh (conj (proj2 wf) dr)))).
  - apply Nat.max_lub_iff in dep as [dl dr]. rewrite (proj2 (build u v)). exact (proj2 (combine_columns
      (ih (conj (proj1 wf) dl)) (jh (conj (proj2 wf) dr)))).
  - destruct i as [|[|[|i]]];[right;left|right;right;left|right;right;right;left|lia];reflexivity.
Qed.

Theorem reflect u v : admitted 3 u -> admitted 3 v -> column u = column v -> vlevel_equiv u v.
Proof.
  intros [hu du] [hv dv] eq. apply (proj1 (RayMinimum.exact 3 0) u v hu hv du dv).
  unfold column in eq. assert (same : forall xs, In xs points -> vlevel_eval xs u = vlevel_eval xs v).
  { induction points as [|a points ih];[contradiction|].
    cbn [map] in eq. injection eq as h t. intros xs [<-|m];[exact h|now apply ih]. }
  intros xs m. apply same,in_or_app. now left.
Qed.

Lemma query e i : admitted 3 e ->
  vlevel_eval (nth i points []) e = nth i (column e) 0.
Proof.
  intro ok. unfold column.
  assert (z : vlevel_eval [] e = 0).
  { clear i. unfold admitted in ok.
    induction e;cbn [vlevel_wf depth vlevel_eval] in *;try lia.
    - destruct ok as [[a b] d]. apply Nat.max_lub_iff in d as [dl dr]. specialize (IHe1 (conj a dl)).
      specialize (IHe2 (conj b dr)). lia.
    - destruct ok as [[a b] d]. apply Nat.max_lub_iff in d as [dl dr]. rewrite (IHe2 (conj b dr)). reflexivity.
    - destruct n;reflexivity. }
  replace (nth i (map (fun xs => vlevel_eval xs e) points) 0) with
    (nth i (map (fun xs => vlevel_eval xs e) points) (vlevel_eval [] e)) by now rewrite z.
  symmetry. exact (map_nth (fun xs => vlevel_eval xs e) points [] i).
Qed.

Print Assumptions same_exact.
Print Assumptions table.
Print Assumptions combine_columns.
Print Assumptions build.
Print Assumptions covered.
Print Assumptions reflect.
Print Assumptions query.
