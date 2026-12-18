(** Every value of a universe expression is attained by one guarded
    affine expression dominated globally by the original. The guards
    retain their order, because an outer imax can erase an inner test.
    Repeated tests of one parameter may be removed inside its own guard. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition base (i : option nat) := match i with None => VLZero | Some p => VLParam p end.
Fixpoint bump (k : nat) (b : VLevel) :=
  match k with 0 => b | S j => VLSucc (bump j b) end.
Fixpoint guard (g : list nat) (b : VLevel) :=
  match g with [] => b | i :: gs => VLIMax (guard gs b) (VLParam i) end.

Lemma eval_bump ls k b : vlevel_eval ls (bump k b) = k + vlevel_eval ls b.
Proof. induction k; cbn; congruence. Qed.

Lemma imax_ge_r x y : y <= vlevel_imax_nat x y.
Proof. destruct y; cbn; lia. Qed.

Lemma imax_ge_l x y : 0 < y -> x <= vlevel_imax_nat x y.
Proof. destruct y; cbn; lia. Qed.

Lemma imax_le_max x y : vlevel_imax_nat x y <= Nat.max x y.
Proof. destruct y; cbn; lia. Qed.

Lemma imax_le x y v :
  y <= v -> (0 < y -> x <= v) -> vlevel_imax_nat x y <= v.
Proof. destruct y; cbn; intros h k; [lia|apply Nat.max_lub; [apply k; lia|assumption]]. Qed.

Lemma control U u ls :
  vlevel_wf U u -> 0 < vlevel_eval ls u ->
  (forall r, 0 < vlevel_eval r u) \/
  exists i, i < U /\ 0 < nth i ls 0 /\ forall r, nth i r 0 <= vlevel_eval r u.
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i]; cbn [vlevel_wf vlevel_eval];
    intros h p.
  - lia.
  - left. intros; lia.
  - destruct (Nat.eq_dec (vlevel_eval ls u) 0).
    + destruct (jh (proj2 h) ltac:(lia)) as [l|[i [hi [hn ge]]]].
      * left. intro r. specialize (l r). lia.
      * right. exists i. repeat split; try assumption. intro r. specialize (ge r). lia.
    + destruct (ih (proj1 h) ltac:(lia)) as [l|[i [hi [hn ge]]]].
      * left. intro r. specialize (l r). lia.
      * right. exists i. repeat split; try assumption. intro r. specialize (ge r). lia.
  - assert (q : 0 < vlevel_eval ls v).
    { destruct (vlevel_eval ls v); [inversion p|lia]. }
    destruct (jh (proj2 h) q) as [l|[i [hi [hn ge]]]].
    + left. intro r. eapply Nat.lt_le_trans; [exact (l r)|apply imax_ge_r].
    + right. exists i. repeat split; try assumption. intro r.
      eapply Nat.le_trans; [exact (ge r)|apply imax_ge_r].
  - right. exists i. repeat split; auto.
Qed.

Lemma guard_delete i g b r :
  0 < nth i r 0 ->
  vlevel_eval r (guard (remove Nat.eq_dec i g) b) <= vlevel_eval r (guard g b).
Proof.
  intro p. induction g as [|j g ih]; [apply Nat.le_refl|].
  cbn [guard remove vlevel_eval]. destruct (Nat.eq_dec i j) as [->|ne].
  - eapply Nat.le_trans; [exact ih|now apply imax_ge_l].
  - cbn [guard vlevel_eval]. destruct (nth j r 0); cbn; lia.
Qed.

Definition fires (r : list nat) g := forall i, In i g -> 0 < nth i r 0.
Definition legal U g := forall i, In i g -> i < U.

Lemma guard_lower r g b :
  fires r g -> vlevel_eval r b <= vlevel_eval r (guard g b).
Proof.
  induction g as [|i g ih]; [intros; apply Nat.le_refl|].
  intro h. cbn [guard vlevel_eval]. eapply Nat.le_trans.
  - apply ih. intros j hj. apply h. now right.
  - apply imax_ge_l. apply h. now left.
Qed.

Lemma guard_incr r g i k :
  vlevel_eval r (guard g (bump (S k) i)) <= S (vlevel_eval r (guard g (bump k i))).
Proof.
  induction g as [|j g ih]; [apply Nat.le_refl|].
  cbn [guard vlevel_eval]. destruct (nth j r 0); cbn [vlevel_imax_nat]; lia.
Qed.

Lemma nodup_removed i g : NoDup g -> NoDup (remove Nat.eq_dec i g).
Proof.
  induction 1; [constructor|]. cbn [remove]. destruct (Nat.eq_dec i x); [assumption|].
  constructor; [|assumption]. intros h. apply in_remove in h. tauto.
Qed.

Definition achieves U u ls g i k :=
  legal U g /\ NoDup g /\ fires ls g /\ vlevel_wf U (base i) /\
  vlevel_eval ls (bump k (base i)) = vlevel_eval ls u /\
  vlevel_le (guard g (bump k (base i))) u.

Theorem guarded_witness U u ls :
  vlevel_wf U u -> exists g i k, achieves U u ls g i k.
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i]; intro h.
  - exists [],None,0. unfold achieves, legal, fires.
    repeat split; try constructor; try contradiction.
  - destruct (ih h) as [g [i [k [lg [nd [ok [w [e d]]]]]]]].
    exists g,i,(S k). repeat split; try assumption.
    + cbn [vlevel_eval bump]. now rewrite e.
    + intro r. eapply Nat.le_trans; [apply guard_incr|].
      exact (proj1 (Nat.succ_le_mono _ _) (d r)).
  - destruct h as [hu hv]. destruct (le_dec (vlevel_eval ls u) (vlevel_eval ls v)).
    + destruct (jh hv) as [g [i [k [lg [nd [ok [w [e d]]]]]]]].
      exists g,i,k. repeat split; try assumption.
      * cbn [vlevel_eval]. lia.
      * intro r. eapply Nat.le_trans; [exact (d r)|apply Nat.le_max_r].
    + destruct (ih hu) as [g [i [k [lg [nd [ok [w [e d]]]]]]]].
      exists g,i,k. repeat split; try assumption.
      * cbn [vlevel_eval]. lia.
      * intro r. eapply Nat.le_trans; [exact (d r)|apply Nat.le_max_l].
  - destruct h as [hu hv]. destruct (Nat.eq_dec (vlevel_eval ls v) 0) as [hv0|hp].
    + exists [],None,0. unfold achieves, legal, fires.
      repeat split; try constructor; try contradiction.
      * cbn [vlevel_eval]. now rewrite hv0.
      * intros r. apply Nat.le_0_l.
    + destruct (le_dec (vlevel_eval ls u) (vlevel_eval ls v)).
      * destruct (jh hv) as [g [i [k [lg [nd [ok [w [e d]]]]]]]].
        exists g,i,k. repeat split; try assumption.
        -- cbn [vlevel_eval]. destruct (vlevel_eval ls v); cbn; lia.
        -- intro r. eapply Nat.le_trans; [exact (d r)|apply imax_ge_r].
      * destruct (ih hu) as [g [i [k [lg [nd [ok [w [e d]]]]]]]].
        assert (top : vlevel_eval ls (bump k (base i)) = vlevel_eval ls (VLIMax u v)).
        { cbn [vlevel_eval]. destruct (vlevel_eval ls v); cbn; lia. }
        destruct (@control U v ls hv ltac:(lia)) as [always|[p [bound [hit ge]]]].
        -- exists g,i,k. repeat split; try assumption.
           intro r. eapply Nat.le_trans; [exact (d r)|apply imax_ge_l; apply always].
        -- exists (p :: remove Nat.eq_dec p g), i, k.
           repeat split; try assumption.
           ++ intros j [<-|hj]; [exact bound|]. apply lg.
              apply in_remove in hj. exact (proj1 hj).
           ++ constructor; [apply remove_In|now apply nodup_removed].
           ++ intros j [<-|hj]; [exact hit|]. apply ok.
              apply in_remove in hj. exact (proj1 hj).
           ++ intro r. cbn [guard vlevel_eval]. apply imax_le.
              ** eapply Nat.le_trans; [exact (ge r)|apply imax_ge_r].
              ** intro pos. eapply Nat.le_trans; [apply guard_delete; exact pos|].
                 eapply Nat.le_trans; [exact (d r)|apply imax_ge_l].
                 exact (Nat.lt_le_trans _ _ _ pos (ge r)).
  - exists [],(Some i),0. unfold achieves, legal, fires.
    repeat split; try constructor; try contradiction; try assumption.
Qed.

Definition ceiling U u := vlevel_eval (repeat 1 U) u.

Theorem offset_bound U u ls g i k :
  achieves U u ls g i k -> k <= ceiling U u.
Proof.
  intros [l [_ [_ [_ [_ d]]]]].
  assert (hf : fires (repeat 1 U) g).
  { intros p h. rewrite nth_repeat_lt by exact (l p h). lia. }
  unfold ceiling. eapply Nat.le_trans; [|apply d].
  eapply Nat.le_trans; [|exact (guard_lower _ hf)].
  rewrite eval_bump. lia.
Qed.

Print Assumptions control.
Print Assumptions guarded_witness.
Print Assumptions offset_bound.
