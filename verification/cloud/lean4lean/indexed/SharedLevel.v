(** Finite witnesses for rank transfer. Preserve the zero pattern
    so imax takes exactly the same branches under rescaling. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint depth e :=
  match e with
  | VLZero | VLParam _ => 0
  | VLSucc v => S (depth v)
  | VLMax u v | VLIMax u v => Nat.max (depth u) (depth v)
  end.

Lemma map_zero f xs i : f 0 = 0 -> nth i (map f xs) 0 = f (nth i xs 0).
Proof. intro z. rewrite <- (map_nth f xs 0), z. reflexivity. Qed.

Definition clip b x := Nat.min x (S b).

Lemma clipped b xs e :
  clip b (vlevel_eval (map (clip b) xs) e) = clip b (vlevel_eval xs e).
Proof.
  induction e as [|e ih|e ih v jh|e ih v jh|i]; cbn [vlevel_eval]; try reflexivity.
  - unfold clip in *. lia.
  - unfold clip in *. lia.
  - unfold clip in *. unfold vlevel_imax_nat.
    destruct (vlevel_eval (map _ _) v), (vlevel_eval xs v); lia.
  - rewrite map_zero by reflexivity. unfold clip. lia.
Qed.

Definition raise d x := match x with 0 => 0 | S k => S k + d end.

Lemma raised d xs e :
  let a := vlevel_eval xs e in
  let b := vlevel_eval (map (raise d) xs) e in
  (a = 0 <-> b = 0) /\ b <= a+d /\ (depth e < a -> b = a+d).
Proof.
  induction e as [|e ih|e ih v jh|e ih w jh|i]; cbn [depth vlevel_eval] in *; try lia.
  - unfold vlevel_imax_nat. destruct (vlevel_eval (map _ _) w), (vlevel_eval xs w); lia.
  - rewrite map_zero by reflexivity. unfold raise. destruct (nth i xs 0); lia.
Qed.

(** Fold small positive variables down to 1. Large variables can
    be sent to any positive value, all using the same parameter. *)
Definition pulse b t x := if x <=? b then Nat.min x 1 else S t.

Lemma pulsed b t xs e :
  let a := vlevel_eval xs e in
  let z := vlevel_eval (map (pulse b t) xs) e in
  (a = 0 <-> z = 0) /\ (a <= b -> z <= S (depth e)) /\
  (b + depth e < a -> t < z).
Proof.
  induction e as [|e ih|e ih v jh|e ih w jh|i]; cbn [depth vlevel_eval] in *; try lia.
  - unfold vlevel_imax_nat. destruct (vlevel_eval (map _ _) w), (vlevel_eval xs w); lia.
  - rewrite map_zero by reflexivity. unfold pulse. destruct (Nat.leb_spec (nth i xs 0) b); lia.
Qed.

Definition leap u v b xs := vlevel_eval xs u <= b /\ b < vlevel_eval xs v.
Definition gap u v xs := vlevel_eval xs u + depth v < vlevel_eval xs v.

Lemma leap_clip u v b xs : leap u v b xs -> leap u v b (map (clip b) xs).
Proof.
  pose proof (clipped b xs u). pose proof (clipped b xs v). unfold leap,clip in *. lia.
Qed.

Lemma leap_raise u v b xs d : depth v <= b -> leap u v b xs ->
  leap u v (b+d) (map (raise d) xs).
Proof.
  pose proof (raised d xs u). pose proof (raised d xs v). unfold leap. cbv zeta in *. lia.
Qed.

Definition jump u v := S (depth u) + depth v.

Lemma gap_pulse u v xs : gap u v xs ->
  gap u v (map (pulse (vlevel_eval xs u) (jump u v)) xs).
Proof.
  pose proof (pulsed (vlevel_eval xs u) (jump u v) xs u).
  pose proof (pulsed (vlevel_eval xs u) (jump u v) xs v).
  unfold gap,jump in *. cbv zeta in *. lia.
Qed.

(** Enumerate exactly d coordinates, padding missing values with zero. *)
Fixpoint grid d b : list (list nat) :=
  match d with
  | 0 => [[]]
  | S k => flat_map (fun i => map (cons i) (grid k b)) (seq 0 (S b))
  end.

Lemma on_grid d b xs : Forall (fun x => x <= b) xs ->
  exists ys, In ys (grid d b) /\ forall i, i < d -> nth i ys 0 = nth i xs 0.
Proof.
  revert xs. induction d as [|d ih]; intros xs h.
  - exists []. split; [now left|lia].
  - assert (t : Forall (fun x => x <= b) (tl xs)) by (destruct h; cbn; auto).
    assert (p : hd 0 xs <= b) by (destruct h; cbn; lia).
    destruct (ih _ t) as [ys [m e]]. exists (hd 0 xs::ys). split.
    + cbn [grid]. apply in_flat_map. exists (hd 0 xs). split.
      * apply in_seq. lia.
      * now apply in_map.
    + intros [|i] hi; destruct xs; cbn [hd nth] in *; auto.
      all: specialize (e i ltac:(lia)); cbn [tl] in e; rewrite e; now destruct i.
Qed.

Lemma same_eval d xs ys :
  (forall i, i < d -> nth i ys 0 = nth i xs 0) ->
  forall v, vlevel_wf d v -> vlevel_eval ys v = vlevel_eval xs v.
Proof.
  intros h v. induction v; cbn [vlevel_wf vlevel_eval]; intros w;
    auto; destruct w; f_equal; auto.
Qed.

Print Assumptions map_zero.
Print Assumptions clipped.
Print Assumptions raised.
Print Assumptions pulsed.
Print Assumptions leap_clip.
Print Assumptions leap_raise.
Print Assumptions gap_pulse.
Print Assumptions on_grid.
Print Assumptions same_eval.
