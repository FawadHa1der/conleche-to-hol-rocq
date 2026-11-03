(** Semantic agreement for the exact definite-assignment reads. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLDefAssign.
Import ListNotations X64Words AguaL AguaLDefAssign.
Set Implicit Arguments.
Module AguaLDefAssignAgreement.
Definition Agree (N : nat -> Prop) D s t :=
  heap s=heap t /\ forall x, In x D \/ N x -> locals s x=locals t x.
Definition Reads (N : nat -> Prop) D vs := forall x, In x vs -> In x D \/ N x.
Lemma reads_left N D xs ys : Reads N D (xs++ys) -> Reads N D xs.
Proof. unfold Reads; intros H x X; apply H; apply in_or_app; auto. Qed.
Lemma reads_right N D xs ys : Reads N D (xs++ys) -> Reads N D ys.
Proof. unfold Reads; intros H x X; apply H; apply in_or_app; auto. Qed.
Arguments reads_left {N D xs ys} _.
Arguments reads_right {N D xs ys} _.
Lemma reads_accumulated N D vs R : (forall x, In x (rdA D vs R) -> N x) ->
  Reads N D vs /\ (forall x, In x R -> N x).
Proof.
  intro H; split.
  - intros x X; destruct (in_dec Nat.eq_dec x D); auto. right; apply H; apply rdA_spec; auto.
  - intros x X; apply H; apply rdA_spec; auto.
Qed.
Arguments reads_accumulated {N D vs R} _.
Lemma agree_mono N D E s t : Agree N E s t ->
  (forall x, In x D -> In x E) -> Agree N D s t.
Proof. intros [M L] Sub; split; [exact M|intros x [X|X]; apply L; auto]. Qed.
Lemma agree_set N D s t x v : Agree N D s t -> Agree N (insV x D) (setLoc s x v) (setLoc t x v).
Proof.
  intros [M L]; split; [exact M|]. intros y Y; cbn [setLoc locals].
  destruct (Nat.eqb y x) eqn:E; [reflexivity|].
  apply Nat.eqb_neq in E. apply L. destruct Y as [Y|Y]; [apply insV_spec in Y; intuition|auto].
Qed.
Lemma agree_sets N xs vs D s t : Agree N D s t -> Agree N (xs++D) (setLocs s xs vs) (setLocs t xs vs).
Proof.
  revert vs D s t; induction xs as [|x xs IH]; intros vs D s t A; [exact A|].
  cbn [setLocs]; eapply agree_mono; [apply IH; apply agree_set; exact A|].
  intros y Y; apply in_app_iff in Y; apply in_app_iff.
  destruct Y as [[E|Y]|Y]; [right; apply insV_spec; auto|auto|right; apply insV_spec; auto].
Qed.
Lemma agree_heap N D s t m : Agree N D s t -> Agree N D (setHeap s m) (setHeap t m).
Proof. intros [M L]; split; [reflexivity|exact L]. Qed.
Lemma expr_agreement e N D s t : Agree N D s t -> Reads N D (exprRV e) -> evalE e s=evalE e t.
Proof.
  intros A; induction e; intro R; cbn [exprRV] in R; cbn [evalE];
    try reflexivity; try (rewrite (proj1 A); reflexivity).
  - rewrite (proj2 A n); [reflexivity|apply R; simpl; auto].
  - rewrite (IHe1 (reads_left R)),(IHe2 (reads_right R)); reflexivity.
  - rewrite (IHe R),(proj1 A); reflexivity.
  - rewrite (IHe R),(proj1 A); reflexivity.
  - rewrite (IHe1 (reads_left R)),(IHe2 (reads_right R)); reflexivity.
  - rewrite (IHe R); reflexivity.
  - rewrite (IHe1 (reads_left R)),(IHe2 (reads_right R)),(proj1 A); reflexivity.
  - rewrite (IHe R),(proj1 A); reflexivity.
  - rewrite (IHe R),(proj1 A); reflexivity.
  - rewrite (IHe1 (reads_left R)),(IHe2 (reads_right R)),(proj1 A); reflexivity.
  - rewrite (IHe1 (reads_left R)),(IHe2 (reads_right R)),(proj1 A); reflexivity.
Qed.
Lemma warr_agreement a N D s t : Agree N D s t -> Reads N D (warrRV a) -> evalWarr a s=evalWarr a t.
Proof. intros A R; destruct a; [reflexivity|cbn [evalWarr]; rewrite (expr_agreement _ A R); reflexivity]. Qed.
Lemma cond_agreement c N D s t : Agree N D s t -> Reads N D (condRV c) -> evalC c s=evalC c t.
Proof.
  intros A; induction c; intro R; cbn [condRV] in R; cbn [evalC].
  - rewrite (expr_agreement _ A (reads_left R)),(expr_agreement _ A (reads_right R)); reflexivity.
  - rewrite (IHc1 (reads_left R)),(IHc2 (reads_right R)); reflexivity.
  - rewrite (IHc1 (reads_left R)),(IHc2 (reads_right R)); reflexivity.
  - rewrite (IHc R); reflexivity.
Qed.
Lemma args_agreement es N D s t : Agree N D s t -> Reads N D (flat_map exprRV es) -> evalArgs es s=evalArgs es t.
Proof.
  intros A; induction es as [|e es IH]; intro R; [reflexivity|]. cbn [flat_map] in R.
  cbn [evalArgs]; rewrite (expr_agreement _ A (reads_left R)),(IH (reads_right R)); reflexivity.
Qed.
Definition Related {A} (Q : A -> state -> state -> Prop) (r1 r2 : result (A*state)) :=
  match r1,r2 with
  | Error e,Error f => e=f
  | Ok (v,s),Ok (w,t) => v=w /\ Q v s t
  | _,_ => False end.
Definition Post N D E r s t := Agree N D s t /\
  (r=Normal -> exists D', E=Some D' /\ Agree N D' s t).
Lemma related_map {A} (Q T : A -> state -> state -> Prop) r1 r2 :
  (forall v s t, Q v s t -> T v s t) -> Related Q r1 r2 -> Related T r1 r2.
Proof. intros H; destruct r1 as [[v s]|e],r2 as [[w t]|f]; cbn [Related]; intuition. Qed.
Lemma related_bind {A B} (Q : A -> state -> state -> Prop) (T : B -> state -> state -> Prop)
  r1 r2 (f g : A -> state -> result (B*state)) : Related Q r1 r2 ->
  (forall v s t, Q v s t -> Related T (f v s) (g v t)) ->
  Related T (bind r1 (fun '(v,s)=>f v s)) (bind r2 (fun '(v,s)=>g v s)).
Proof.
  destruct r1 as [[v s]|e],r2 as [[w t]|f0]; cbn [Related bind]; try contradiction.
  - intros [-> A0] H; apply H; exact A0.
  - intros -> H; reflexivity.
Qed.
Lemma post_mono N D E F r s t : Post N E F r s t ->
  (forall x, In x D -> In x E) -> Post N D F r s t.
Proof. intros [A P] Sub; split; [eapply agree_mono; eauto|exact P]. Qed.
Lemma post_meet_left N D E F r s t : Post N D E r s t -> Post N D (meetD E F) r s t.
Proof.
  intros [A P]; split; [exact A|]. intro R; destruct (P R) as [D' [-> H]].
  destruct F as [F|]; cbn [meetD].
  - eexists; split; [reflexivity|]. eapply agree_mono; [exact H|]. intros x X; apply filter_In in X; tauto.
  - eauto.
Qed.
Lemma post_meet_right N D E F r s t : Post N D F r s t -> Post N D (meetD E F) r s t.
Proof.
  intros [A P]; split; [exact A|]. intro R; destruct (P R) as [D' [-> H]].
  destruct E as [E|]; cbn [meetD].
  - eexists; split; [reflexivity|]. eapply agree_mono; [exact H|].
    intros x X; apply filter_In in X; apply contains_spec; tauto.
  - eauto.
Qed.
End AguaLDefAssignAgreement.
