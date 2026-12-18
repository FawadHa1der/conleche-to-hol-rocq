(** Fuel is the maximal depth of recursive comparison, including the
    weak-head and inference searches at each node. A successful answer
    cannot change if more fuel is supplied, even on ill-typed inputs. *)
From Joint Require Import StratDecSpec StratDecSpine StratDecHeads
  StrengthDecPi EquationsProof NestRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint runConvert (n : nat) : CompareAt :=
  match n with
  | 0 => fun _ _ _ => None
  | S m => fun G x y =>
    match isProof m G x with
    | None => None
    | Some true => Some true
    | Some false =>
      match headRun m x, headRun m y with
      | Some p, Some q => runHeads m (runConvert m) G p q
      | _, _ => None
      end
    end
  end.

Definition runTypes : CompareFn :=
  fun n G x y => optAnd (same_sort n G x y) (runConvert n G x y).

Definition runGeneral : CompareFn :=
  fun n G x y =>
    match inferTypeRun n G x, inferTypeRun n G y with
    | Some A, Some B => optAnd (runTypes n G A B) (runConvert n G x y)
    | _, _ => None
    end.

Definition refines (a b : option bool) :=
  forall v, a = Some v -> b = Some v.

Lemma optAnd_refines {a b a' b'} :
  refines a a' -> refines b b' -> refines (optAnd a b) (optAnd a' b').
Proof.
  intros ha hb. destruct a as [[]|]; [rewrite (ha true eq_refl);exact hb|
    rewrite (ha false eq_refl);now intros ? ?|intros ? h; discriminate].
Qed.

Definition cmp_refines (c d : CompareAt) :=
  forall G x y, refines (c G x y) (d G x y).

Lemma spines_refine {c d} :
  cmp_refines c d -> cmp_refines (compareSpines c) (compareSpines d).
Proof.
  intros cd G x. induction x; intros []; try (now intros ? ?).
  cbn [compareSpines]. apply optAnd_refines; [apply IHx1|apply cd].
Qed.

Lemma heads_refine {n m c d} :
  n <= m -> cmp_refines c d ->
  cmp_refines (runHeads n c) (runHeads m d).
Proof.
  intros le cd G x y. destruct x,y; unfold runHeads;
    try apply cd; try (now intros ? ?); try apply (spines_refine cd).
  apply optAnd_refines; apply optAnd_refines; try apply cd;
    intros b eq; exact (same_sort_mono eq le).
Qed.

Theorem runConvert_mono {n m G x y b} :
  runConvert n G x y = Some b -> n <= m -> runConvert m G x y = Some b.
Proof.
  revert m G x y b. induction n as [|n ih]; intros [|m] G x y b run le;
    try lia; cbn [runConvert] in run |- *; try discriminate.
  assert (le' : n <= m) by lia.
  destruct (isProof n G x) as [[]|] eqn:pr; [| |discriminate];
    rewrite (isProof_mono pr le'); [exact run|].
  destruct (headRun n x) as [p|] eqn:rx; [|discriminate].
  destruct (headRun n y) as [q|] eqn:ry; [|discriminate].
  rewrite (headRun_mono rx le'), (headRun_mono ry le').
  refine (@heads_refine n m _ _ le' _ G p q b run).
  intros G' x' y' b' eq. exact (ih m G' x' y' b' eq le').
Qed.

Theorem runTypes_mono {n m G x y b} :
  runTypes n G x y = Some b -> n <= m -> runTypes m G x y = Some b.
Proof.
  intros run le. unfold runTypes in *.
  eapply optAnd_refines; [| |exact run].
  - intros v eq. exact (same_sort_mono eq le).
  - intros v eq. exact (runConvert_mono eq le).
Qed.

Theorem runGeneral_mono {n m G x y b} :
  runGeneral n G x y = Some b -> n <= m -> runGeneral m G x y = Some b.
Proof.
  unfold runGeneral. intros run le.
  destruct (inferTypeRun n G x) as [A|] eqn:tx; [|discriminate].
  destruct (inferTypeRun n G y) as [B|] eqn:ty; [|discriminate].
  rewrite (inferTypeRun_mono tx le), (inferTypeRun_mono ty le).
  eapply optAnd_refines; [| |exact run].
  - intros v eq. exact (runTypes_mono eq le).
  - intros v eq. exact (runConvert_mono eq le).
Qed.

Print Assumptions runConvert_mono.
Print Assumptions runTypes_mono.
Print Assumptions runGeneral_mono.
