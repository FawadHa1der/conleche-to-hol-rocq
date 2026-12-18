(** Two exact scalar probes for the source's right-max decision.
    The zero probe and the large-parameter probe can choose different
    arms. Once the parameter has been split, a single arm suffices. *)
From Stdlib Require Import List Bool Arith PeanoNat ZArith Lia.
From ConLeche Require Import Syntax LevelCompare SetTheory.
Import ListNotations UniverseCompare.
Unset Implicit Arguments.
Open Scope nat_scope.

Definition axis (p : Name) (n : nat) (q : Name) :=
  if Name_eqb p q then n else 0.

Lemma axis_at p n : axis p n p = n.
Proof. unfold axis. now rewrite Name_eqb_refl. Qed.

Fixpoint axis_depth (t : Level) : nat :=
  match t with
  | LZero | LParam _ => 0
  | LSucc a => S (axis_depth a)
  | LMax a b | LIMax a b => Nat.max (axis_depth a) (axis_depth b)
  end.

(** In strict mode, occurrences of p need a successor above them.
    Every imax starts strict mode anew on its right operand. *)
Fixpoint stable (p : Name) (strict : bool) (t : Level) : bool :=
  match t with
  | LZero => true
  | LParam q => negb (strict && Name_eqb p q)
  | LSucc a => stable p false a
  | LMax a b => stable p strict a && stable p strict b
  | LIMax a b => stable p strict a && stable p true b
  end.

Lemma stable_weaken p t strict :
  stable p true t = true -> stable p strict t = true.
Proof.
  destruct strict; [auto|].
  induction t; cbn [stable]; try (intros; reflexivity); try (intros; assumption);
    rewrite !andb_true_iff; tauto.
Qed.

Lemma axis_bottom t rho : Level_eval (fun _ => 0) t <= Level_eval rho t.
Proof.
  induction t; cbn [Level_eval]; try lia.
  unfold imaxNat. destruct (Level_eval (fun _ => 0) t2), (Level_eval rho t2); lia.
Qed.

Lemma axis_positive p n t (rho : Name -> nat) :
  0 < Level_eval (axis p n) t ->
  (0 < rho p \/ stable p true t = true) ->
  0 < Level_eval rho t.
Proof.
  induction t as [|a IH|a A b B|a A b B|q];
    cbn [Level_eval stable]; intros Pos H.
  - lia.
  - lia.
  - assert (0 < Level_eval (axis p n) a \/ 0 < Level_eval (axis p n) b) as Cases by lia.
    rewrite andb_true_iff in H.
    destruct Cases as [Ha|Hb].
    + specialize (A Ha ltac:(tauto)). lia.
    + specialize (B Hb ltac:(tauto)). lia.
  - rewrite andb_true_iff in H. unfold imaxNat in *.
    assert (0 < Level_eval (axis p n) b) as Hb
      by (destruct (Level_eval (axis p n) b) eqn:E; lia).
    specialize (B Hb ltac:(tauto)). destruct (Level_eval rho b); lia.
  - unfold axis in Pos. destruct (Name_eqb p q) eqn:E; [|lia].
    apply Name_eqb_eq in E. subst q. try rewrite Name_eqb_refl in H.
    destruct H; [assumption|discriminate].
Qed.

(** A value exceeding the offset budget must carry p. This comparison
    permits arbitrary valuations of every other parameter. *)
Lemma axis_growth p n t rho :
  axis_depth t < Level_eval (axis p n) t ->
  (0 < rho p \/ stable p false t = true) ->
  Level_eval (axis p n) t + rho p <= Level_eval rho t + n.
Proof.
  induction t as [|a IH|a A b B|a A b B|q];
    cbn [Level_eval axis_depth stable]; intros High H.
  - lia.
  - specialize (IH ltac:(lia) H). lia.
  - rewrite andb_true_iff in H.
    destruct (Nat.le_ge_cases (Level_eval (axis p n) a) (Level_eval (axis p n) b)).
    + specialize (B ltac:(lia) ltac:(tauto)). lia.
    + specialize (A ltac:(lia) ltac:(tauto)). lia.
  - rewrite andb_true_iff in H.
    assert (0 < Level_eval (axis p n) b) as Hb
      by (unfold imaxNat in High; destruct (Level_eval (axis p n) b) eqn:E; lia).
    pose proof (axis_positive p n b rho Hb ltac:(tauto)) as Hr.
    assert (forall x y, 0 < y -> imaxNat x y = Nat.max x y) as Im
      by (intros x [|y]; [lia|reflexivity]).
    rewrite Im in High by exact Hb. rewrite !Im by assumption.
    destruct (Nat.le_ge_cases (Level_eval (axis p n) a) (Level_eval (axis p n) b)).
    + specialize (B ltac:(lia) ltac:(pose proof (stable_weaken p b false); tauto)). lia.
    + specialize (A ltac:(lia) ltac:(tauto)). lia.
  - unfold axis in *. destruct (Name_eqb p q) eqn:E; [|lia].
    apply Name_eqb_eq in E. subst q. lia.
Qed.

Definition large_enough (n : nat) (t : Level) (d : Z) :=
  (Z.of_nat (axis_depth t) + d < Z.of_nat n)%Z.
Definition axis_pass p n t d :=
  (Z.of_nat n <= Z.of_nat (Level_eval (axis p n) t) + d)%Z.
Definition base_pass t d := (0 <= Z.of_nat (Level_eval (fun _ => 0%nat) t) + d)%Z.

Lemma axis_dominates p n t d rho :
  large_enough n t d -> axis_pass p n t d ->
  (0 < rho p \/ stable p false t = true) ->
  (Z.of_nat (rho p) <= Z.of_nat (Level_eval rho t) + d)%Z.
Proof.
  unfold large_enough, axis_pass. intros Size Wins H.
  pose proof (axis_growth p n t rho ltac:(lia) H). lia.
Qed.

Theorem two_axis_probes p t d n :
  large_enough n t d ->
  (LeqSem (LParam p) t d <-> base_pass t d /\ axis_pass p n t d).
Proof.
  intro Size. split.
  - intro L. split.
    + exact (L (fun _ => 0)).
    + specialize (L (axis p n)). cbn [Level_eval] in L. now rewrite axis_at in L.
  - intros [Base Large] rho. cbn [Level_eval].
    destruct (Nat.eq_dec (rho p) 0).
    + unfold base_pass in Base. pose proof (axis_bottom t rho). lia.
    + apply (axis_dominates p n t d rho Size Large). left. lia.
Qed.

Theorem stable_arm p a b d :
  stable p false (LMax a b) = true ->
  (LeqSem (LParam p) (LMax a b) d <->
   LeqSem (LParam p) a d \/ LeqSem (LParam p) b d).
Proof.
  cbn [stable]. rewrite andb_true_iff. intros [Sa Sb]. split.
  - intro H.
    pose (n := S (Nat.max (axis_depth a) (axis_depth b) + Z.to_nat d)).
    assert (large_enough n a d /\ large_enough n b d) as [Ha Hb]
      by (unfold large_enough, n; lia).
    specialize (H (axis p n)). cbn [Level_eval] in H. rewrite axis_at in H.
    destruct (Nat.le_ge_cases (Level_eval (axis p n) a) (Level_eval (axis p n) b)).
    + right. intro rho. apply (axis_dominates p n b d rho Hb); [unfold axis_pass; lia|tauto].
    + left. intro rho. apply (axis_dominates p n a d rho Ha); [unfold axis_pass; lia|tauto].
  - intros [H|H] rho; specialize (H rho); cbn [Level_eval] in *; lia.
Qed.

Print Assumptions two_axis_probes.
Print Assumptions stable_arm.
