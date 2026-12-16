(** A mathematical witness that the service obligation is consistent.
    Distinct addresses for the two imported functions suffice. The
    witness specifies output and an observed ABI return, with no
    claim about execution of a particular libc implementation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64OutputData X64MainReturnFrame X64OutputService.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64OutputData X64MainReturnFrame X64OutputService.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputServiceModel.

Lemma valid_head x xs :
  validChars (x::xs) = true -> 1 <= x < 256 /\ validChars xs = true.
Proof.
  unfold validChars. cbn [forallb]. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt. trivial.
Qed.

Lemma first_byte m p xs :
  CString m p xs -> option_map UB (m (offset p 0)) = Some (hd 0 xs).
Proof.
  intros [Valid At]. destruct xs as [|x xs].
  - rewrite (At 0%nat (B 0) eq_refl). cbn [option_map hd].
    rewrite UB_B,Z.mod_small by lia. reflexivity.
  - rewrite (At 0%nat (B x) eq_refl). cbn [option_map hd].
    destruct (valid_head _ _ Valid) as [Range _].
    rewrite UB_B,Z.mod_small by lia. reflexivity.
Qed.

Lemma advance m p x xs :
  CString m p (x::xs) -> CString m (add p (W 1)) xs.
Proof.
  intros [Valid At]. split; [exact (proj2 (valid_head _ _ Valid))|].
  intros i v Hit. rewrite offset_next. exact (At (Datatypes.S i) v Hit).
Qed.

Lemma string_unique m p xs ys :
  CString m p xs -> CString m p ys -> xs = ys.
Proof.
  revert p ys. induction xs as [|x xs IH]; intros p ys A B'.
  all: pose proof (eq_trans (eq_sym (first_byte _ _ _ A)) (first_byte _ _ _ B')) as Head.
  all: destruct ys as [|y ys]; cbn [hd] in Head.
  all: try injection Head as Eq.
  - reflexivity.
  - destruct (valid_head _ _ (proj1 B')) as [Range _]. lia.
  - destruct (valid_head _ _ (proj1 A)) as [Range _]. lia.
  - subst y. f_equal. exact (IH _ _ (advance _ _ _ _ A) (advance _ _ _ _ B')).
Qed.

Lemma arg_unique s r xs ys : arg s r xs -> arg s r ys -> xs = ys.
Proof. exact (string_unique (dmem (machine s)) (regs (machine s) r) xs ys). Qed.

Lemma disjoint_formats pre :
  [111;107;32;37;108;108;117;10] <> pre ++ [37;115;37;115;10].
Proof.
  intro Bad. apply (f_equal (@rev Z)) in Bad.
  rewrite rev_app_distr in Bad. cbn [rev app] in Bad. discriminate.
Qed.

Theorem unique (value : Z -> word) s xs ys :
  value 2642560 <> value 2642472 ->
  Invocation value s xs -> Invocation value s ys -> xs = ys.
Proof.
  intros Diff A B'.
  destruct A as [x P X|P _ X _|p a b P _ _ X S M];
    destruct B' as [y Q Y|Q _ Y _|q c d Q _ _ Y T N].
  - rewrite (arg_unique _ _ _ _ X Y). reflexivity.
  - exact (False_rect _ (Diff (eq_trans (eq_sym P) Q))).
  - exact (False_rect _ (Diff (eq_trans (eq_sym P) Q))).
  - exact (False_rect _ (Diff (eq_trans (eq_sym Q) P))).
  - reflexivity.
  - exact (False_rect _ (disjoint_formats q (arg_unique _ _ _ _ X Y))).
  - exact (False_rect _ (Diff (eq_trans (eq_sym Q) P))).
  - exact (False_rect _ (disjoint_formats p (arg_unique _ _ _ _ Y X))).
  - pose proof (arg_unique _ _ _ _ X Y) as Same. apply app_inv_tail in Same.
    rewrite Same,(arg_unique _ _ _ _ S T),(arg_unique _ _ _ _ M N). reflexivity.
Qed.

Definition model value s payload resumed :=
  Invocation value s payload /\ Restores 4194304 s resumed.

Theorem model_serves first (value : Z -> word) :
  value 2642560 <> value 2642472 -> Serves first value (model value).
Proof.
  intros Different n bits s left xs _ [target Read] Call. split.
  - exists xs, (State (setReg (machine s) RSP (add (regs (machine s) RSP) (W 8))) target).
    split; [exact Call|]. split; [exact Read|]. split; [reflexivity|].
    split; intros; reflexivity.
  - intros payload resumed [Inv Frame].
    exact (conj (unique _ _ _ _ Different Inv Call) Frame).
Qed.

End X64OutputServiceModel.
Print Assumptions X64OutputServiceModel.model_serves.
