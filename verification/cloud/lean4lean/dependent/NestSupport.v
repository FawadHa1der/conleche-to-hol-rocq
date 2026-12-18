(** Canonicalization independent of both the ambient parameter count
    and the syntax of irrelevant parameters. A level's semantic support
    is represented here by the least sufficient prefix length. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import UniverseBridge StratDecLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint trim (m : nat) (u : VLevel) : VLevel :=
  match u with
  | VLZero => VLZero
  | VLSucc v => VLSucc (trim m v)
  | VLMax v w => VLMax (trim m v) (trim m w)
  | VLIMax v w => VLIMax (trim m v) (trim m w)
  | VLParam i => if i <? m then VLParam i else VLZero
  end.

Lemma trim_eval m u ls :
  vlevel_eval ls (trim m u) = vlevel_eval (firstn m ls) u.
Proof.
  induction u; cbn [trim vlevel_eval]; try congruence.
  revert n ls. induction m as [|m ih]; intros [|i] [|x ls]; cbn; try reflexivity.
  - destruct m as [|m]; [reflexivity|]. now destruct (i <=? m).
  - specialize (ih i ls). destruct m as [|m]; [exact ih|].
    cbn in ih. destruct (i <=? m); exact ih.
Qed.

Lemma trim_wf m u : vlevel_wf m (trim m u).
Proof.
  induction u; cbn [trim vlevel_wf]; try tauto.
  destruct (Nat.ltb_spec n m); [assumption|exact I].
Qed.

Lemma width_iff m u : width u <= m <-> vlevel_wf m u.
Proof.
  induction u; cbn [width vlevel_wf]; try tauto; try lia.
  - now rewrite Nat.max_lub_iff, IHu1, IHu2.
  - now rewrite Nat.max_lub_iff, IHu1, IHu2.
Qed.

Lemma trim_identity m u : vlevel_wf m u -> trim m u = u.
Proof.
  induction u; cbn [trim vlevel_wf]; intros h; try reflexivity.
  - now rewrite (IHu h).
  - now rewrite (IHu1 (proj1 h)), (IHu2 (proj2 h)).
  - now rewrite (IHu1 (proj1 h)), (IHu2 (proj2 h)).
  - now rewrite (proj2 (Nat.ltb_lt _ _) h).
Qed.

Definition enough m u := vlevel_equiv (trim m u) u.

Lemma enough_congr m u v :
  vlevel_equiv u v -> enough m u -> enough m v.
Proof.
  intros e h ls. rewrite trim_eval, <- (e _), <- (e ls), <- trim_eval. apply h.
Qed.

Fixpoint searchWidth (n : nat) (u : VLevel) : option nat :=
  match n with
  | 0 => if strat_levelb (trim 0 u) u then Some 0 else None
  | S m => match searchWidth m u with
           | Some k => Some k
           | None => if strat_levelb (trim n u) u then Some n else None
           end
  end.

Lemma searchWidth_spec n u :
  match searchWidth n u with
  | Some m => enough m u /\ m <= n /\ forall k, enough k u -> m <= k
  | None => forall k, enough k u -> n < k
  end.
Proof.
  induction n as [|n ih].
  - cbn [searchWidth]. destruct (strat_levelb (trim 0 u) u) eqn:e.
    + split; [now apply strat_levelb_iff|]. split; [lia|intros; lia].
    + intros [|k] h; [|lia]. rewrite (proj2 (strat_levelb_iff _ _) h) in e. discriminate.
  - cbn [searchWidth]. destruct (searchWidth n u) as [m|].
    + destruct ih as [h [b small]]. exact (conj h (conj (Nat.le_trans _ _ _ b
                                           (Nat.le_succ_diag_r _)) small)).
    + destruct (strat_levelb (trim (S n) u) u) eqn:e.
      * split; [now apply strat_levelb_iff|]. split; [lia|exact ih].
      * intros k h. specialize (ih _ h).
        destruct (Nat.eq_dec (S n) k) as [<-|]; [|lia].
        rewrite (proj2 (strat_levelb_iff _ _) h) in e. discriminate.
Qed.

Definition support u :=
  match searchWidth (width u) u with Some i => i | None => width u end.

Theorem support_min u :
  enough (support u) u /\ support u <= width u /\
  forall m, enough m u -> support u <= m.
Proof.
  pose proof (searchWidth_spec (width u) u) as e. unfold support.
  destruct (searchWidth (width u) u); [exact e|].
  exfalso. apply (Nat.lt_irrefl (width u)). apply e. unfold enough.
  rewrite (trim_identity (proj1 (width_iff _ _) (Nat.le_refl _))). apply vlevel_equiv_refl.
Qed.

Theorem support_congr u v : vlevel_equiv u v -> support u = support v.
Proof.
  intro e. destruct (support_min u) as [hu [_ su]].
  destruct (support_min v) as [hv [_ sv]].
  apply Nat.le_antisymm.
  - exact (su _ (enough_congr (vlevel_equiv_symm e) hv)).
  - exact (sv _ (enough_congr e hu)).
Qed.

Print Assumptions support_min.
Print Assumptions support_congr.
