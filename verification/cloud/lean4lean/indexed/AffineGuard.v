(** Zero tests for shared levels. Only input variables occurring in a
    guard matter. A successor cannot be zero. The left subtree of an
    imax never determines whether that imax is zero. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint support e : list nat :=
  match e with
  | VLZero | VLSucc _ => []
  | VLMax a b => support a ++ support b
  | VLIMax _ b => support b
  | VLParam i => [i]
  end.

Fixpoint tests e : list nat :=
  match e with
  | VLZero | VLParam _ => []
  | VLSucc a => tests a
  | VLMax a b => tests a ++ tests b
  | VLIMax a b => support b ++ tests a ++ tests b
  end.

Definition marked (z:list nat) i := existsb (Nat.eqb i) z.
Fixpoint off z e :=
  match e with
  | VLZero => true
  | VLSucc _ => false
  | VLParam i => marked z i
  | VLMax a b => off z a && off z b
  | VLIMax _ b => off z b
  end.

(** A mark means this variable is held at zero. Unmarked variables
    are unrestricted. Only the original valuation used for completeness
    has to agree exactly on the tested variables. *)
Definition covers z xs := forall i, In i z -> nth i xs 0 = 0.
Definition records z xs ids := forall i, In i ids -> nth i xs 0 = 0 -> In i z.

Lemma marked_iff z i : marked z i = true <-> In i z.
Proof.
  unfold marked. rewrite existsb_exists. split.
  - intros [k [m e]]. apply Nat.eqb_eq in e. now subst.
  - intro m. exists i. now rewrite Nat.eqb_refl.
Qed.

Lemma records_cat z xs ids js :
  records z xs (ids ++ js) <-> records z xs ids /\ records z xs js.
Proof.
  unfold records. split.
  - intro h. split; intros i m; apply h, in_app_iff; auto.
  - intros [p q] i m. apply in_app_iff in m. destruct m; auto.
Qed.

Lemma off_sound z xs e : covers z xs -> off z e = true -> vlevel_eval xs e = 0.
Proof.
  intros h. induction e; cbn [off vlevel_eval]; intro t; try discriminate; try reflexivity.
  - apply andb_true_iff in t as [l r]. now rewrite (IHe1 l),(IHe2 r).
  - now rewrite (IHe2 t).
  - apply h,marked_iff,t.
Qed.

Lemma off_complete z xs e :
  records z xs (support e) -> vlevel_eval xs e = 0 -> off z e = true.
Proof.
  induction e; cbn [off support vlevel_eval]; intros p h; try discriminate; try reflexivity.
  - apply records_cat in p. rewrite andb_true_iff. split; [apply IHe1|apply IHe2]; tauto || lia.
  - apply IHe2; [exact p|]. unfold vlevel_imax_nat in h. destruct (vlevel_eval xs e2);lia.
  - apply marked_iff. apply p; [now left|exact h].
Qed.

Definition guarded e := nodup Nat.eq_dec (tests e).
Fixpoint masks (ids:list nat) :=
  match ids with
  | [] => [[]]
  | i::js => let ms := masks js in ms ++ map (cons i) ms
  end.

Lemma mask_count ids : length (masks ids) = 2 ^ length ids.
Proof.
  induction ids as [|i ids ih]; [reflexivity|].
  cbn [length masks]. rewrite length_app,length_map,ih,Nat.pow_succ_r by lia. lia.
Qed.

Lemma mask_cover xs ids : exists z, In z (masks ids) /\ covers z xs /\ records z xs ids.
Proof.
  induction ids as [|i ids [z [m [p q]]]].
  - exists []. split; [now left|]. split; intros k [].
  - destruct (Nat.eq_dec (nth i xs 0) 0).
    + exists (i::z). split; [apply in_app_iff;right;now apply in_map|].
      split.
      * intros k [<-|h]; auto.
      * intros k [<-|h] eq; [now left|right;auto].
    + exists z. split; [apply in_app_iff;now left|]. split; [exact p|].
      intros k [<-|h] eq; [contradiction|auto].
Qed.

Theorem enumerate xs e :
  exists z, In z (masks (guarded e)) /\ covers z xs /\ records z xs (tests e).
Proof.
  destruct (mask_cover xs (guarded e)) as [z [m [p q]]].
  exists z. split; [exact m|]. split; [exact p|].
  intros i h. apply q,nodup_In,h.
Qed.

Lemma monotone d xs ys e : vlevel_wf d e ->
  (forall i, i < d -> nth i xs 0 <= nth i ys 0) ->
  vlevel_eval xs e <= vlevel_eval ys e.
Proof.
  intros w h. induction e; cbn [vlevel_wf vlevel_eval] in *; auto.
  - now apply le_n_S,IHe.
  - apply Nat.max_le_compat; [apply IHe1|apply IHe2];tauto.
  - specialize (IHe1 (proj1 w)). specialize (IHe2 (proj2 w)).
    unfold vlevel_imax_nat. destruct (vlevel_eval xs e2), (vlevel_eval ys e2); lia.
Qed.

Print Assumptions marked_iff.
Print Assumptions records_cat.
Print Assumptions off_sound.
Print Assumptions off_complete.
Print Assumptions mask_count.
Print Assumptions mask_cover.
Print Assumptions enumerate.
Print Assumptions monotone.
