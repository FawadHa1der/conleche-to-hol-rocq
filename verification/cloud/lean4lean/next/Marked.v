(** Two numerical valuations distinguish symbolic levels with identical
    high values and different low values. For a high primary rank, the
    bare atom records one test on the secondary valuation. Since D only
    observes tokens headed by ty, the universe's decoding is unchanged. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum.
From Joint Require Export SparseGraph SparseUniverse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition M (n m i j : nat) : Val := fun t =>
  match t with
  | atom => U n i atom \/ (n <= i /\ j = m)
  | _ => U n i t
  end.

Lemma m_sort n m i j :
  El (M n m (S i) (S j)) (M n m i j).
Proof.
  split.
  - intros [|s|F t] h.
    + destruct h as [old|[hi _]].
      * exact (proj1 (u_sort n i) _ old).
      * right. split; [lia|constructor].
    + exact (proj1 (u_sort n i) _ h).
    + contradiction.
  - intros [|s|F t] z h _ l; try contradiction; now inversion l.
Qed.

Lemma m_pi n m i j i' j' A B :
  El (M n m i j) A -> (forall x, El A x -> El (M n m i' j') (B x)) ->
  El (M n m (vlevel_imax_nat i i') (vlevel_imax_nat j j')) (pi A B).
Proof. exact (@u_pi n i i' A B). Qed.

Lemma m_thin n m i j x y A : i <= n ->
  El (M n m i j) A -> El A x -> El A y -> eqv x y.
Proof. exact (@u_thin n i A x y). Qed.

Lemma mark_test n m i j :
  M n m i j (ty atom) <-> n <= i.
Proof.
  split.
  - intros [[e _]|[h _]]; lia.
  - intro h. destruct (Nat.eq_dec n i).
    + left. auto.
    + right. split; [lia|constructor].
Qed.

Lemma mark_read n i j m : n <= i ->
  (M n m i j atom <-> j = m).
Proof. cbn. lia. Qed.

Lemma mark_low n i j m : S (S i) <= n ->
  eqv (M n m i j) (fun _ => False).
Proof.
  intros low [|s|F t]; cbn; split; try contradiction; intuition lia.
Qed.

Lemma high_or_constant n u :
  (exists ls, n <= vlevel_eval ls u) \/
  (exists k, k < n /\ forall ls, vlevel_eval ls u = k).
Proof.
  pose proof (ceiling_spec u) as spec. destruct (ceiling u) as [k|].
  - destruct (le_lt_dec n k) as [hi|lo].
    + left. exists []. now rewrite spec.
    + right. exists k. auto.
  - left. exact (spec n).
Qed.

Lemma high_recovers n u v :
  (forall m ls js,
    eqv (M n m (vlevel_eval ls u) (vlevel_eval js u))
        (M n m (vlevel_eval ls v) (vlevel_eval js v))) ->
  (exists ls, n <= vlevel_eval ls u) -> vlevel_equiv u v.
Proof.
  intros agree [ls hi] js.
  specialize (agree (vlevel_eval js u) ls js).
  assert (hv : n <= vlevel_eval ls v).
  { apply (proj1 (mark_test n (vlevel_eval js u) _ (vlevel_eval js v))).
    apply agree. apply mark_test. exact hi. }
  symmetry. apply (proj1 (@mark_read n _ _ _ hv)).
  apply agree. apply (proj2 (@mark_read n _ _ _ hi)). reflexivity.
Qed.

Theorem marked_exact n u v :
  (forall m ls js,
    eqv (M n m (vlevel_eval ls u) (vlevel_eval js u))
        (M n m (vlevel_eval ls v) (vlevel_eval js v))) <->
  vlevel_equiv u v \/
    ((forall ls, S (S (vlevel_eval ls u)) <= n) /\
     (forall ls, S (S (vlevel_eval ls v)) <= n)).
Proof.
  split.
  - intro agree.
    destruct (high_or_constant n u) as [hi|[i [li ui]]].
    + left. exact (high_recovers agree hi).
    + destruct (high_or_constant n v) as [hi|[j [lj vj]]].
      * left. apply vlevel_equiv_symm. eapply high_recovers; [|exact hi].
        intros m ls js. exact (eqv_sym (agree m ls js)).
      * pose proof (agree 0 [] [] atom) as p. rewrite ui,vj in p. cbn in p.
        destruct (Nat.eq_dec i j) as [e|ne].
        -- left. intro ls. now rewrite ui,vj.
        -- right. split; intro ls; [rewrite ui|rewrite vj]; lia.
  - intros [e|[a b]] m ls js.
    + rewrite (e ls), (e js). apply eqv_refl.
    + exact (eqv_trans (@mark_low n _ _ _ (a ls)) (eqv_sym (@mark_low n _ _ _ (b ls)))).
Qed.

Print Assumptions m_sort.
Print Assumptions m_pi.
Print Assumptions m_thin.
Print Assumptions mark_test.
Print Assumptions mark_read.
Print Assumptions mark_low.
Print Assumptions high_or_constant.
Print Assumptions high_recovers.
Print Assumptions marked_exact.
