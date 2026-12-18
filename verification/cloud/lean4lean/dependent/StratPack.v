(** A compact table of observed universe instances. We keep a single
    position per semantic equivalence class. Syntactically different
    level vectors may share it, so validity of every original instance
    must still be checked before using the smaller table. *)
From Stdlib Require Import Bool.
From Joint Require Export StratEraseRaw.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition instances := list (list VLevel).
Definition equivalent := Forall2 vlevel_equiv.

Fixpoint pack (N : instances) : instances :=
  match N with
  | [] => []
  | x :: rest =>
    let M := pack rest in
    if existsb (levels_match x) M then M else x :: M
  end.

Lemma pack_subset N : incl (pack N) N.
Proof.
  induction N as [|x N ih]; [apply incl_refl|].
  cbn [pack]. destruct (existsb (levels_match x) (pack N)).
  - intros y hy. right. now apply ih.
  - intros y [->|hy]; [now left|right;now apply ih].
Qed.

Lemma pack_length N : length (pack N) <= length N.
Proof.
  induction N; cbn [pack]; [lia|].
  destruct (existsb _ _); cbn; lia.
Qed.

Lemma pack_covers {N x} : In x N -> exists y, In y (pack N) /\ equivalent x y.
Proof.
  induction N as [|z N ih]; [contradiction|].
  cbn [pack]. intros [<-|h].
  - destruct (existsb (levels_match z) (pack N)) eqn:e.
    + apply existsb_exists in e. destruct e as [y [in_y hit]].
      exists y. exact (conj in_y (proj1 (levels_match_iff _ _) hit)).
    + exists z. exact (conj (or_introl eq_refl) (Forall2_vlevel_equiv_refl z)).
  - destruct (ih h) as [y [in_y eq]]. exists y. split; [|exact eq].
    destruct (existsb _ _); [exact in_y|now right].
Qed.

Definition distinctClasses (N : instances) :=
  ForallOrdPairs (fun x y => ~ equivalent x y) N.

Lemma pack_distinct N : distinctClasses (pack N).
Proof.
  induction N as [|x N ih]; [constructor|].
  cbn [pack]. destruct (existsb (levels_match x) (pack N)) eqn:hit; [exact ih|].
  constructor; [|exact ih]. apply Forall_forall. intros y in_y eq.
  assert (bad : existsb (levels_match x) (pack N) = true).
  { apply existsb_exists. exists y. exact (conj in_y (proj2 (levels_match_iff _ _) eq)). }
  congruence.
Qed.

Lemma slot_agree M x y : equivalent x y -> slot M x = slot M y.
Proof.
  intro eq. induction M as [|a M ih]; [reflexivity|].
  cbn [slot]. destruct (levels_match a x) eqn:h.
  - pose proof (Forall2_vlevel_equiv_trans (proj1 (levels_match_iff _ _) h) eq) as e.
    now rewrite (proj2 (levels_match_iff _ _) e).
  - destruct (levels_match a y) eqn:g.
    + pose proof (Forall2_vlevel_equiv_trans (proj1 (levels_match_iff _ _) g)
        (Forall2_vlevel_equiv_symm eq)) as e.
      rewrite (proj2 (levels_match_iff _ _) e) in h. discriminate.
    + now rewrite ih.
Qed.

Lemma slot_packed {N x} : In x N -> slot (pack N) x < length (pack N).
Proof.
  intro hx. destruct (pack_covers hx) as [y [hy eq]].
  rewrite (slot_agree _ eq). exact (slot_bound hy).
Qed.

Lemma slot_packed_prefix {N x} :
  In x N -> slot (pack N ++ N) x = slot (pack N) x.
Proof.
  intro hx. destruct (pack_covers hx) as [y [hy eq]].
  rewrite (slot_agree _ eq), (slot_agree (pack N) eq).
  rewrite (slot_ideq (in_or_app _ N _ (or_introl hy))), (slot_ideq hy).
  exact (@ideq_incl (pack N) N y hy).
Qed.

Print Assumptions pack_length.
Print Assumptions pack_covers.
Print Assumptions pack_distinct.
Print Assumptions slot_packed.
Print Assumptions slot_packed_prefix.
