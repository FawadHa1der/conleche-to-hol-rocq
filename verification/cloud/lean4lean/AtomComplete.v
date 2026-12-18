(** One separating valuation per left atom. The right list can have
    arbitrarily many atoms. The same valuation defeats all of them
    together whenever no single one dominates the left atom. *)
From Stdlib Require Import List Bool Arith PeanoNat Lia.
From LeanPort Require Import Syntax Universes.
Import ListNotations.
Unset Implicit Arguments.

Definition atom_ok (a : sublevel) : Prop :=
  match a with
  | SubConst _ k => 0 < k
  | SubVar p n _ => name_mem n p = true
  end.

Definition offset (a : sublevel) : nat :=
  match a with SubConst _ k | SubVar _ _ k => k end.

Fixpoint max_offset (ys : list sublevel) : nat :=
  match ys with
  | [] => 0
  | y :: rest => Nat.max (offset y) (max_offset rest)
  end.

Definition atom_guard (a : sublevel) : list name :=
  match a with SubConst p _ | SubVar p _ _ => p end.

(** Set exactly the names of the left guard positive. A constant
    competes against the smallest positive values. A variable instead
    needs its own name strictly above every other variable plus offset. *)
Definition probe (a : sublevel) (M : nat) (x : name) : nat :=
  match a with
  | SubConst p _ => if name_mem x p then 1 else 0
  | SubVar p n _ =>
      if name_mem x p then (if name_eqb n x then M + 2 else 1) else 0
  end.

Theorem probe_range a M x :
  probe a M x = 0 \/ probe a M x = 1 \/ probe a M x = M + 2.
Proof.
  destruct a as [p k | p n k]; cbn [probe].
  - destruct (name_mem x p); [right; left | left]; reflexivity.
  - destruct (name_mem x p); [|left; reflexivity].
    right. destruct (name_eqb n x); [right | left]; reflexivity.
Qed.

Lemma probe_support a M x :
  negb (Nat.eqb (probe a M x) 0) = name_mem x (atom_guard a).
Proof.
  destruct a as [p k | p n k]; cbn [probe atom_guard].
  - destruct (name_mem x p); reflexivity.
  - destruct (name_mem x p); [|reflexivity].
    destruct (name_eqb n x); [|reflexivity].
    apply Bool.negb_true_iff. apply Nat.eqb_neq. lia.
Qed.

Lemma probe_guard a M q :
  guard_holds (probe a M) q = guard_subset q (atom_guard a).
Proof.
  unfold guard_holds, guard_subset.
  induction q as [|x q IH]; [reflexivity|].
  cbn [forallb]. now rewrite probe_support, IH.
Qed.

Lemma guard_self p : guard_subset p p = true.
Proof.
  unfold guard_subset. rewrite forallb_forall.
  intros n h. apply name_mem_spec. exact h.
Qed.

Lemma probe_const p k M :
  sublevel_eval (probe (SubConst p k) M) (SubConst p k) = k.
Proof.
  cbn [sublevel_eval]. rewrite probe_guard. cbn [atom_guard].
  now rewrite guard_self.
Qed.

Lemma probe_var p n k M :
  name_mem n p = true ->
  sublevel_eval (probe (SubVar p n k) M) (SubVar p n k) = M + 2 + k.
Proof.
  intro h. cbn [sublevel_eval]. rewrite probe_guard. cbn [atom_guard].
  rewrite guard_self. cbn [probe]. now rewrite h, name_eqb_refl.
Qed.

Lemma probe_positive a M :
  atom_ok a -> 0 < sublevel_eval (probe a M) a.
Proof.
  destruct a as [p k | p n k]; intro h.
  - rewrite probe_const. exact h.
  - rewrite (probe_var p n k M h). lia.
Qed.

Lemma probe_beats a b M :
  atom_ok a -> atom_ok b -> offset b <= M ->
  sublevel_le a b = false ->
  sublevel_eval (probe a M) b < sublevel_eval (probe a M) a.
Proof.
  intros ha hb bound fail.
  destruct a as [p k | p n k].
  - change (0 < k) in ha. rewrite probe_const.
    destruct b as [q j | q m j].
    + cbn [sublevel_eval]. rewrite probe_guard. cbn [atom_guard].
      destruct (guard_subset q p) eqn:g; [|exact ha].
      cbn [sublevel_le] in fail. rewrite g in fail.
      change ((k <=? j) = false) in fail. apply Nat.leb_gt in fail. exact fail.
    + cbn [sublevel_eval]. rewrite probe_guard. cbn [atom_guard].
      destruct (guard_subset q p) eqn:g; [|exact ha].
      change (name_mem m q = true) in hb.
      cbn [sublevel_le] in fail. rewrite g, hb in fail.
      change ((k <=? S j) = false) in fail. apply Nat.leb_gt in fail.
      cbn [probe]. destruct (name_mem m p); lia.
  - rewrite (probe_var p n k M ha).
    destruct b as [q j | q m j].
    + change (j <= M) in bound.
      cbn [sublevel_eval]. rewrite probe_guard. cbn [atom_guard].
      destruct (guard_subset q p); lia.
    + change (j <= M) in bound.
      cbn [sublevel_eval]. rewrite probe_guard. cbn [atom_guard].
      destruct (guard_subset q p) eqn:g; [|lia].
      cbn [probe]. destruct (name_eqb n m) eqn:same.
      * cbn [sublevel_le] in fail. rewrite g, same in fail.
        change ((k <=? j) = false) in fail. apply Nat.leb_gt in fail.
        destruct (name_mem m p); lia.
      * destruct (name_mem m p); lia.
Qed.

Theorem atom_separates a ys M :
  atom_ok a -> Forall atom_ok ys -> max_offset ys <= M ->
  existsb (sublevel_le a) ys = false ->
  sublevels_eval (probe a M) ys < sublevel_eval (probe a M) a.
Proof.
  intros ha hs. induction hs as [|b bs hb hbs IH].
  - intros _ _. exact (probe_positive a M ha).
  - intros bound fail. cbn [max_offset] in bound.
    cbn [existsb] in fail. apply Bool.orb_false_iff in fail as [head tail].
    assert (h : offset b <= M) by lia.
    assert (t : max_offset bs <= M) by lia.
    pose proof (probe_beats a b M ha hb h head) as win.
    specialize (IH t tail). cbn [sublevels_eval]. lia.
Qed.

(** A single concrete comparison is exact for the entire right list. *)
Theorem atom_probe_exact a ys M :
  atom_ok a -> Forall atom_ok ys -> max_offset ys <= M ->
  (existsb (sublevel_le a) ys = true <->
   sublevel_eval (probe a M) a <= sublevels_eval (probe a M) ys).
Proof.
  intros ha hs bound. split.
  - rewrite existsb_exists. intros [b [inside le]].
    eapply Nat.le_trans.
    + exact (sublevel_le_sound (probe a M) a b le).
    + exact (sublevel_member_bound (probe a M) b ys inside).
  - intro le. destruct (existsb (sublevel_le a) ys) eqn:test; [reflexivity|].
    pose proof (atom_separates a ys M ha hs bound test). lia.
Qed.

Print Assumptions atom_separates.
Print Assumptions atom_probe_exact.
