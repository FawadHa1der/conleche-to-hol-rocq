(** Changing a proposition by a marker can be visible at the type
    itself but invisible when that proposition is a product domain.
    Reuse the five-argument graph without changing the recursor. *)
From Joint Require Import ConstantGraph FibreRec FibreSound.
From Joint Require DualReader.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma decoded A B : eqv A B -> eqv (D A) (D B).
Proof. intros e s. exact (e (ty s)). Qed.

Lemma pi_decoded A A' B B' :
  eqv (D A) (D A') ->
  (forall x y, eqv x y -> eqv (B x) (B' y)) ->
  eqv (pi A B) (pi A' B').
Proof.
  intros e body [|[|t|F t]|]; try reflexivity.
  assert (q : eqv (C A F) (C A' F)).
  { intro s. unfold C. rewrite (e s). reflexivity. }
  change (finite_in F (D A) /\ B (C A F) (ty t) <->
          finite_in F (D A') /\ B' (C A' F) (ty t)).
  rewrite (body _ _ q (ty t)). split; intros [fin h]; split; try assumption.
  - intros s hs. apply e. exact (fin s hs).
  - intros s hs. apply e. exact (fin s hs).
Qed.

Definition marked S := lam (T S) DualReader.probe.
Definition motive S H := pi (T S) (fun i => pi (app (marked S) i) (fun _ => H)).
Definition result S H := pi (motive S H) (fun M =>
  pi (fib M (P S) emp) (fun x => pi (fib M (Q S) emp) (fun y =>
    pi (T S) (fun i => pi (app (marked S) i) (fun t => fib M i t))))).

Lemma blind S x y : eqv (D (app (family S) x)) (D (app (marked S) y)).
Proof.
  intro s. split.
  - intros [F [_ [_ bad]]]. contradiction.
  - intros [F [_ [_ [bad _]]]]. discriminate.
Qed.

Lemma motive_eq S H : eqv (mot S H) (motive S H).
Proof.
  apply pi_decoded; [apply eqv_refl|]. intros x y _.
  apply pi_decoded; [apply blind|]. intros. apply eqv_refl.
Qed.

Lemma result_eq S H : eqv (typ S H) (result S H).
Proof.
  apply pi_decoded; [apply decoded,motive_eq|].
  intros M N e. apply pi_decoded.
  - apply decoded. exact (app_congr (app_congr e (eqv_refl _)) (eqv_refl _)).
  - intros x y _. apply pi_decoded.
    + apply decoded. exact (app_congr (app_congr e (eqv_refl _)) (eqv_refl _)).
    + intros z w _. apply pi_decoded; [apply eqv_refl|].
      intros i j ij. apply pi_decoded; [apply blind|].
      intros s t st. exact (app_congr (app_congr e ij) st).
Qed.

Lemma rec_in S H : El (result S H) (rec S H).
Proof. exact (El_congr (result_eq _ _) (eqv_refl _) (rec_el S H)). Qed.

Lemma motive_in S H M : El (motive S H) M -> El (mot S H) M.
Proof. exact (El_congr (eqv_sym (motive_eq S H)) (eqv_refl M)). Qed.

Print Assumptions decoded.
Print Assumptions pi_decoded.
Print Assumptions blind.
Print Assumptions motive_eq.
Print Assumptions result_eq.
Print Assumptions rec_in.
Print Assumptions motive_in.
