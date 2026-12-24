(** Count output tests by their supports. The outer windows coincide
    with WindowExactCount.eligible. On the inner block discard both
    constant supports, which coincide when the block is empty. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries WindowCount WindowExact WindowExactCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition outer h k : list word := eligible h k.
Definition inner h : list word :=
  remove (list_eq_dec Bool.bool_dec) (repeat false h) (omit_word true h).

Lemma outer_spec h k w : In w (outer h k) <->
  length w = width h k /\ skipn (S k) w <> repeat true h /\
  firstn k (List.tl w) <> repeat false k.
Proof. exact (admissible h k w). Qed.

Lemma outer_nodup h k : NoDup (outer h k).
Proof. apply unique_supports. Qed.

Lemma outer_size h k : length (outer h k) = 2*(2^h-1)*(2^k-1).
Proof. apply supports. Qed.

Lemma inner_spec h w : In w (inner h) <->
  length w = h /\ w <> repeat true h /\ w <> repeat false h.
Proof.
  unfold inner. split.
  - intro m. apply in_remove in m as [m ne]. apply retained in m. tauto.
  - intros [len [t f]]. apply in_in_remove;[exact f|]. now apply retained.
Qed.

Lemma inner_count h : NoDup (inner h) /\ length (inner h) = 2^h-2.
Proof.
  destruct h as [|h];[split;[constructor|reflexivity]|].
  destruct (erased true (S h)) as [nd [len _]].
  assert (m : In (repeat false (S h)) (omit_word true (S h))).
  { apply retained. split;[apply repeat_length|discriminate]. }
  destruct (in_split _ _ m) as [l [r eq]].
  rewrite eq in nd,len. apply NoDup_remove in nd as [nd free].
  unfold inner. rewrite eq,remove_app,remove_cons,<-remove_app,notin_remove by exact free.
  split;[exact nd|]. rewrite length_app in *. cbn [length] in len. lia.
Qed.

Lemma inner_nodup h : NoDup (inner h).
Proof. apply inner_count. Qed.

Lemma inner_size h : length (inner h) = 2^h-2.
Proof. apply inner_count. Qed.

Print Assumptions outer_spec.
Print Assumptions outer_nodup.
Print Assumptions outer_size.
Print Assumptions inner_spec.
Print Assumptions inner_count.
Print Assumptions inner_nodup.
Print Assumptions inner_size.
