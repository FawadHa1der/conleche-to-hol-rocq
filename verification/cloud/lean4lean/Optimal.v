(** Classification of finite alphabets for testing equality. Successor
    depth two is the first at which 1 itself is indispensable. *)
From Stdlib Require Import List Bool Arith PeanoNat Lia.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel.
From Joint Require Import UniverseBridge GuardInvariant LevelDecision Sharp.
Unset Implicit Arguments.

Definition complete_alphabet (D : nat) (A : list nat) : Prop :=
  forall u v, level_has_meta u = false -> level_has_meta v = false ->
    Nat.max (succ_depth u) (succ_depth v) <= D ->
    (forall rho, (forall x, In (rho x) A) -> level_eval rho u = level_eval rho v) ->
    forall rho, level_eval rho u = level_eval rho v.

Definition positive_gap (D : nat) (A : list nat) : Prop :=
  exists l h, In l A /\ In h A /\ 0 < l /\ D + l < h.

Local Lemma lean_clean u : level_has_meta (lean u) = false.
Proof. induction u; cbn [lean level_has_meta]; now rewrite ?IHu, ?IHu1, ?IHu2. Qed.

Local Lemma gap_dec D A : {positive_gap D A} + {~ positive_gap D A}.
Proof.
  set (b := existsb (fun l => existsb (fun h => (0 <? l) && (D + l <? h)) A) A).
  assert (test : b = true <-> positive_gap D A).
  { unfold b, positive_gap. rewrite existsb_exists. split.
    - intros [l [L e]]. apply existsb_exists in e as [h [H ok]].
      rewrite andb_true_iff, !Nat.ltb_lt in ok. exists l, h. tauto.
    - intros [l [h [L [H ok]]]]. exists l. split; [exact L|].
      apply existsb_exists. exists h. rewrite andb_true_iff, !Nat.ltb_lt. auto. }
  destruct b.
  - left. apply test. reflexivity.
  - right. intro g. apply test in g. discriminate.
Qed.

Local Lemma gap_required D A :
  complete_alphabet D A -> In 0 A /\ positive_gap D A.
Proof.
  intro complete.
  assert (nn : ~ ~ (In 0 A /\ positive_gap D A)).
  { intro n. apply (proj1 (sharp_witness D)).
    destruct (sharp_family_size D) as [ed [md _]].
    apply (complete _ _ (lean_clean (exposed D)) (lean_clean (masked D)) ltac:(lia)).
    intros rho r.
    destruct (Nat.eq_dec (level_eval rho (lean (exposed D)))
                         (level_eval rho (lean (masked D)))) as [e|e]; [exact e|].
    exfalso. apply n. apply sharp_lean in e. destruct e as [z [p q]].
    split; [rewrite <- z; apply r|].
    exists (rho (lkey 1)), (rho (lkey 0)). auto. }
  destruct (in_dec Nat.eq_dec 0 A), (gap_dec D A); tauto.
Qed.

Local Lemma one_required D A :
  complete_alphabet D A -> 2 <= D -> In 1 A.
Proof.
  intros complete d. destruct (in_dec Nat.eq_dec 1 A) as [yes|no]; [exact yes|].
  assert (agree : forall rho : name -> nat, (forall x, In (rho x) A) ->
    level_eval rho (LIMax (LSucc (LSucc LZero)) (LParam NameAnon)) =
    level_eval rho (LParam NameAnon)).
  { intros rho r. specialize (r NameAnon). cbn [level_eval].
    destruct (rho NameAnon) as [|[|k]]; [reflexivity|contradiction|lia]. }
  pose proof (complete (LIMax (LSucc (LSucc LZero)) (LParam NameAnon))
                     (LParam NameAnon) eq_refl eq_refl d agree (fun _ => 1)) as bad.
  discriminate.
Qed.

(** Shift positive inputs up by l-1. The monotone map back fixes 0,
    sends 1 through l to 1, then increases by one at each step. *)
Local Definition lift_pos l (k : nat) := match k with 0 => 0 | S i => l + i end.
Local Definition back l k := Nat.min k 1 + (k - l).

Local Lemma back_max l a b :
  back l (Nat.max a b) = Nat.max (back l a) (back l b).
Proof. unfold back. lia. Qed.

Local Lemma back_imax l a b :
  back l (imax_nat a b) = imax_nat (back l a) (back l b).
Proof.
  destruct b; [reflexivity|]. cbn [imax_nat]. rewrite back_max.
  destruct (back l (S b)) eqn:e; [unfold back in e; lia|reflexivity].
Qed.

Local Lemma no_small_positive l (r : name -> nat) u :
  succ_depth u = 0 ->
  level_eval (fun n => lift_pos l (r n)) u = 0 \/
  l <= level_eval (fun n => lift_pos l (r n)) u.
Proof.
  induction u; cbn [succ_depth level_eval]; intro d.
  - lia.
  - lia.
  - specialize (IHu1 ltac:(lia)). specialize (IHu2 ltac:(lia)). lia.
  - specialize (IHu1 ltac:(lia)). specialize (IHu2 ltac:(lia)).
    destruct (level_eval (fun n => lift_pos l (r n)) u2); lia.
  - unfold lift_pos. destruct (r n); lia.
  - lia.
Qed.

Local Lemma back_eval D l r u :
  0 < l -> (2 <= D -> l = 1) -> succ_depth u <= D ->
  back l (level_eval (fun n => lift_pos l (r n)) u) = level_eval r u.
Proof.
  intros p one. induction u; cbn [succ_depth level_eval]; intro d; try reflexivity.
  - specialize (IHu ltac:(lia)). rewrite <- IHu.
    destruct (le_dec 2 D) as [large|small].
    + specialize (one large). unfold back. lia.
    + pose proof (no_small_positive l r u ltac:(lia)). unfold back. lia.
  - rewrite back_max, IHu1, IHu2 by lia. reflexivity.
  - change (back l (imax_nat (level_eval (fun n => lift_pos l (r n)) u1)
                             (level_eval (fun n => lift_pos l (r n)) u2)) =
            imax_nat (level_eval r u1) (level_eval r u2)).
    rewrite back_imax, IHu1, IHu2 by lia. reflexivity.
  - unfold back, lift_pos. destruct (r n); lia.
Qed.

Local Lemma three_suffice D A l h :
  In 0 A -> In l A -> In h A -> 0 < l -> D + l < h ->
  (2 <= D -> l = 1) -> complete_alphabet D A.
Proof.
  intros z lo hi pos gap one u v cu cv bound agree.
  apply (proj1 (exact_equality _ u v cu cv (Nat.le_refl _))).
  apply (proj2 (small_model _ u v (h - l - 1) cu cv (Nat.le_refl _) ltac:(lia))).
  intros r [range _].
  assert (inputs : forall x, In (lift_pos l (r x)) A).
  { intro x. destruct (range x) as [e|[e|e]].
    - now rewrite e.
    - rewrite e. cbn [lift_pos]. now rewrite Nat.add_0_r.
    - replace (lift_pos l (r x)) with h; [exact hi|].
      unfold lift_pos. destruct (r x); lia. }
  rewrite <- (back_eval D l r u pos one ltac:(lia)),
          <- (back_eval D l r v pos one ltac:(lia)).
  now rewrite (agree _ inputs).
Qed.

Theorem alphabet_classification D A :
  complete_alphabet D A <->
  In 0 A /\ positive_gap D A /\ (2 <= D -> In 1 A).
Proof.
  split.
  - intro c. destruct (gap_required _ _ c) as [z g].
    exact (conj z (conj g (one_required _ _ c))).
  - intros [z [[l [h [lo [hi [p g]]]]] one]].
    destruct (le_dec 2 D) as [d|d].
    + apply (three_suffice D A 1 h z (one d) hi); lia.
    + apply (three_suffice D A l h z lo hi p g). lia.
Qed.

Theorem optimal_alphabet D A :
  (forall x, In x A -> x <= D + 2) ->
  (complete_alphabet D A <-> In 0 A /\ In 1 A /\ In (D + 2) A).
Proof.
  intro bound. rewrite alphabet_classification. split.
  - intros [z [[l [h [lo [hi [p g]]]]] _]].
    specialize (bound h hi). assert (l = 1) by lia. subst l.
    replace (D + 2) with h by lia. auto.
  - intros [z [lo hi]]. split; [exact z|]. split; [|auto].
    exists 1, (D + 2). repeat split; auto; lia.
Qed.

Print Assumptions alphabet_classification.
Print Assumptions optimal_alphabet.
