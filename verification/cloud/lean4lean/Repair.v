(** A separate model. Change only the parameter versus max dispatch.
    Keep every signed offset, imax rule, short cut and None result mode. *)
From Stdlib Require Import List Bool Arith PeanoNat ZArith Lia.
From ConLeche Require Import Syntax LevelCompare SetTheory.
From Joint Require Import Axis.
Import ListNotations UniverseCompare.
Unset Implicit Arguments.

Definition test_axis p t (d : Z) :=
  let n := S (axis_depth t + Z.to_nat d) in
  Z.leb 0 (Z.of_nat (Level_eval (fun _ => 0) t) + d) &&
  Z.leb (Z.of_nat n) (Z.of_nat (Level_eval (axis p n) t) + d).

Lemma axis_test_exact p t d :
  test_axis p t d = true <-> LeqSem (LParam p) t d.
Proof.
  unfold test_axis. rewrite andb_true_iff, !Z.leb_le.
  symmetry. apply two_axis_probes. unfold large_enough. lia.
Qed.

Definition patched_step go l r d :=
  match l,r with
  | LParam p,LMax a b => Some (test_axis p (LMax a b) d)
  | _,_ => rest go l r d
  end.

Fixpoint patched fuel l r d :=
  match fuel with
  | 0 => None
  | S k => if Level_eqb l LZero && Z.leb 0 d then Some true
           else if Level_eqb r LZero && Z.ltb d 0 then Some false
           else patched_step (patched k) l r d
  end.

Theorem patched_positive fuel : GoSound (patched fuel).
Proof.
  induction fuel as [|fuel IH]; intros l r d H; [discriminate|].
  cbn [patched] in H.
  destruct (Level_eqb l LZero && Z.leb 0 d) eqn:hz.
  - apply andb_true_iff in hz as [hl hd]. apply Level_eqb_eq in hl. subst l.
    apply Z.leb_le in hd. intro phi. cbn [Level_eval]. lia.
  - destruct (Level_eqb r LZero && Z.ltb d 0); [discriminate|].
    destruct l; destruct r; try (eapply rest_sound; [exact IH|exact H]).
    inversion H as [E]. now apply axis_test_exact.
Qed.

Definition Negative (go : Level -> Level -> Z -> option bool) :=
  forall l r d, go l r d = Some false -> ~ LeqSem l r d.

Lemma and_false a b :
  andThen a b = Some false -> a = Some false \/ b tt = Some false.
Proof. destruct a as [[|]|]; cbn [andThen]; intuition discriminate. Qed.

Lemma cases_negative go : Negative go ->
  forall p l r d, byCases go p l r d = Some false -> ~ LeqSem l r d.
Proof.
  intros IH p l r d H Sem. unfold byCases in H. apply and_false in H as [H|H];
    apply (IH _ _ _ H); intro rho; rewrite !Level_eval_simplify, !eval_subst; apply Sem.
Qed.

Lemma rules_negative go : Negative go ->
  forall l r d, imaxRules go l r d = Some false -> ~ LeqSem l r d.
Proof.
  intros IH l r d h. unfold imaxRules in h.
  repeat match type of h with
    | context [match ?x with _ => _ end] => destruct x eqn:?
    end; try discriminate; try (eapply cases_negative; eauto; fail).
  all: intro Sem; apply (IH _ _ _ h); intro rho; specialize (Sem rho);
    rewrite ?Level_eval_simplify; cbn [Level_eval] in *;
    rewrite <- ?imax_nested, <- ?imax_distrib; exact Sem.
Qed.

Lemma zero_arm a b d :
  LeqSem LZero (LMax a b) d -> LeqSem LZero a d \/ LeqSem LZero b d.
Proof.
  intro H. specialize (H (fun _ => 0)). cbn [Level_eval] in H.
  destruct (Nat.le_ge_cases (Level_eval (fun _ => 0) a) (Level_eval (fun _ => 0) b)).
  - right. intro rho. cbn [Level_eval]. pose proof (axis_bottom b rho). lia.
  - left. intro rho. cbn [Level_eval]. pose proof (axis_bottom a rho). lia.
Qed.

Lemma step_negative go : Negative go -> Negative (patched_step go).
Proof.
  intros IH l r d h.
  destruct l as [|l|a b|a b|n]; destruct r as [|r|x y|x y|m];
    cbn [patched_step rest] in h;
    try discriminate; try (eapply rules_negative; eauto; fail).
  all: try (intro Sem; apply (IH _ _ _ h); intro rho; specialize (Sem rho);
    cbn [Level_eval] in *; lia; fail).
  all: try (intro Sem; apply and_false in h as [F|F];
    apply (IH _ _ _ F); intro rho; specialize (Sem rho);
    cbn [Level_eval] in *; lia; fail).
  - intro Sem. apply zero_arm in Sem. unfold orElse in h.
    destruct (go LZero x d) as [[|]|] eqn:E; try discriminate.
    destruct Sem as [A|B]; [exact (IH _ _ _ E A)|exact (IH _ _ _ h B)].
  - inversion h as [E]. apply Z.leb_gt in E.
    intro Sem. specialize (Sem (fun _ => 0)). cbn [Level_eval] in Sem. lia.
  - destruct (Level_eqb a x && Level_eqb b y && Z.leb 0 d); [discriminate|].
    eapply rules_negative; eauto.
  - intro Sem. specialize (Sem (fun _ => S (Z.to_nat d))). cbn [Level_eval] in Sem. lia.
  - intro Sem. apply axis_test_exact in Sem. congruence.
  - intro Sem. inversion h as [E].
    specialize (Sem (axis n (S (Z.to_nat d)))). cbn [Level_eval] in Sem.
    rewrite axis_at in Sem. unfold axis in Sem.
    destruct (Name_eqb n m) eqn:Eq.
    + apply Name_eqb_eq in Eq. subst m.
      cbn [andb] in E. apply Z.leb_gt in E. lia.
    + lia.
Qed.

Theorem patched_negative fuel : Negative (patched fuel).
Proof.
  induction fuel as [|k IH]; intros l r d H; [discriminate|].
  cbn [patched] in H.
  destruct (Level_eqb l LZero && Z.leb 0 d); [discriminate|].
  destruct (Level_eqb r LZero && Z.ltb d 0) eqn:E.
  - apply andb_true_iff in E as [R D]. apply Level_eqb_eq in R. subst r.
    apply Z.ltb_lt in D. intro Sem. specialize (Sem (fun _ => 0)).
    cbn [Level_eval] in Sem. lia.
  - exact (step_negative _ IH _ _ _ H).
Qed.

Theorem patched_exact fuel l r d b :
  patched fuel l r d = Some b -> (b = true <-> LeqSem l r d).
Proof.
  intro H. destruct b.
  - split; [intros; exact (patched_positive fuel _ _ _ H)|auto].
  - split; [discriminate|intro Sem; exact (False_rect _ (patched_negative fuel _ _ _ H Sem))].
Qed.

Print Assumptions patched_exact.
Definition patched_equiv fuel l r :=
  if Level_eqb l r then Some true else
  if Level_eqb (Level_simplify l) (Level_simplify r) then Some true else
  andThen (patched fuel (Level_simplify l) (Level_simplify r) 0%Z)
    (fun _ => patched fuel (Level_simplify r) (Level_simplify l) 0%Z).

Theorem patched_equiv_exact fuel l r b :
  patched_equiv fuel l r = Some b ->
  (b = true <-> forall rho, Level_eval rho l = Level_eval rho r).
Proof.
  unfold patched_equiv.
  destruct (Level_eqb l r) eqn:Same.
  { apply Level_eqb_eq in Same. subst. intros H. inversion H. split; auto. }
  destruct (Level_eqb (Level_simplify l) (Level_simplify r)) eqn:Equal.
  { apply Level_eqb_eq in Equal. intro H. inversion H. split; [|auto].
    intros _ rho. rewrite <- (Level_eval_simplify rho l), <- (Level_eval_simplify rho r), Equal. reflexivity. }
  intro H. destruct b.
  - apply andThen_true in H as [L R]. split; [|auto]. intros _ rho.
    pose proof (patched_positive fuel _ _ _ L rho) as A.
    pose proof (patched_positive fuel _ _ _ R rho) as B.
    rewrite !Level_eval_simplify in A, B. lia.
  - split; [discriminate|]. intro SameAt.
    apply and_false in H as [L|L]; exfalso; apply (patched_negative fuel _ _ _ L);
      intro rho; rewrite !Level_eval_simplify, SameAt; lia.
Qed.

Print Assumptions patched_equiv_exact.
(** The same amount of comparison fuel preserves every positive verdict.
    On the LZero-left OR branch even false and exhausted results agree. *)
Definition preserves (f g : Level -> Level -> Z -> option bool) :=
  forall l r d, f l r d = Some true -> g l r d = Some true.

Lemma preserves_cases f g : preserves f g -> forall p,
  preserves (byCases f p) (byCases g p).
Proof.
  intros Hyp p l r d h. unfold byCases in *. apply andThen_true in h as [a b].
  unfold andThen. rewrite (Hyp _ _ _ a). exact (Hyp _ _ _ b).
Qed.

Lemma preserves_rules f g : preserves f g ->
  preserves (imaxRules f) (imaxRules g).
Proof.
  intros Hyp l r d h. unfold imaxRules in *.
  repeat match type of h with
    | context [match ?x with _ => _ end] => destruct x eqn:?
    end; try discriminate; try (exact (Hyp _ _ _ h)).
  all: eapply (preserves_cases _ _ Hyp); exact h.
Qed.

Lemma preserves_and f g : preserves f g ->
  forall a b r d, andThen (f a r d) (fun _ => f b r d) = Some true ->
    andThen (g a r d) (fun _ => g b r d) = Some true.
Proof.
  intros Hyp a b r d h. apply andThen_true in h as [A B].
  unfold andThen. rewrite (Hyp _ _ _ A). exact (Hyp _ _ _ B).
Qed.

Lemma patched_zero fuel r d :
  patched fuel LZero r d = leqCore fuel LZero r d.
Proof.
  revert r d. induction fuel as [|k IH]; [reflexivity|]. intros r d.
  rewrite leqCore_step. cbn [patched].
  destruct (Level_eqb LZero LZero && Z.leb 0 d); [reflexivity|].
  destruct (Level_eqb r LZero && Z.ltb d 0); [reflexivity|].
  destruct r as [|u|u v|u v|p]; cbn [patched_step rest]; try reflexivity;
    try (unfold orElse; rewrite !IH; reflexivity); try (rewrite !IH; reflexivity).
  destruct v; cbn [imaxRules]; try rewrite !IH; try reflexivity.
  unfold byCases, andThen. cbn [subst Level_simplify]. now rewrite !IH.
Qed.

Theorem patched_preserves fuel : preserves (leqCore fuel) (patched fuel).
Proof.
  induction fuel as [|k IH]; intros l r d h; [discriminate|].
  rewrite leqCore_step in h. cbn [patched].
  destruct (Level_eqb l LZero && Z.leb 0 d); [exact h|].
  destruct (Level_eqb r LZero && Z.ltb d 0); [exact h|].
  destruct l as [|l|a b|a b|n]; destruct r as [|r|x y|x y|m];
    cbn [patched_step rest] in *; try discriminate; try exact h;
    try (exact (IH _ _ _ h)); try (exact (preserves_rules _ _ IH _ _ _ h));
    try (exact (preserves_and _ _ IH _ _ _ _ h)).
  - unfold orElse in *. rewrite !patched_zero. exact h.
  - destruct (Level_eqb a x && Level_eqb b y && Z.leb 0 d);
      [exact h|exact (preserves_rules _ _ IH _ _ _ h)].
  - f_equal. apply axis_test_exact.
    eapply rest_sound; [exact (leqCore_sound k)|exact h].
Qed.

Theorem patched_equiv_preserves l r :
  isEquiv l r = Some true -> patched_equiv defaultFuel l r = Some true.
Proof.
  unfold isEquiv, patched_equiv, leq.
  destruct (Level_eqb l r); [auto|].
  destruct (Level_eqb (Level_simplify l) (Level_simplify r)); [auto|].
  intro H. apply andThen_true in H as [A B].
  unfold andThen. rewrite (patched_preserves defaultFuel _ _ _ A).
  exact (patched_preserves defaultFuel _ _ _ B).
Qed.

Print Assumptions patched_preserves.
Print Assumptions patched_equiv_preserves.
