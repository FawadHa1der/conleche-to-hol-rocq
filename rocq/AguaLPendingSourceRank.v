(** Count all installed constants before the declaration at index i.
    The rank includes immediate declarations and multi-slot blocks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceInstallSkel.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceRank.

Definition rank ds i :=
  List.length (concat (map SourceInstallSkel.predictSlots (firstn i ds))).

Lemma rank_zero ds : rank ds 0 = 0.
Proof. reflexivity. Qed.

Lemma rank_end ds :
  rank ds (List.length ds) = List.length (concat (map SourceInstallSkel.predictSlots ds)).
Proof. unfold rank. rewrite firstn_all. reflexivity. Qed.

Lemma extend (ds : list Declaration) i d :
  nth_error ds i = Some d -> firstn (S i) ds = firstn i ds ++ [d].
Proof.
  revert i. induction ds as [|x ds IH]; intros [|i] At; try discriminate.
  - cbn [nth_error] in At. injection At as Same. subst x. reflexivity.
  - change (x :: firstn (S i) ds = x :: (firstn i ds ++ [d])).
    rewrite (IH i At). reflexivity.
Qed.

Lemma rank_step ds i d :
  nth_error ds i = Some d ->
  rank ds (S i) = rank ds i + List.length (SourceInstallSkel.predictSlots d).
Proof.
  intro At. unfold rank.
  rewrite (extend ds i d At), map_app, concat_app, length_app.
  cbn [map concat]. rewrite app_nil_r. reflexivity.
Qed.

Lemma rank_bound ds i : rank ds i <= rank ds (List.length ds).
Proof.
  rewrite rank_end. unfold rank.
  pose proof (f_equal (fun l => List.length (concat (map SourceInstallSkel.predictSlots l)))
    (firstn_skipn i ds)) as Split.
  cbv beta in Split. rewrite map_app, concat_app, length_app in Split. lia.
Qed.

End AguaLPendingSourceRank.
Print Assumptions
  AguaLPendingSourceRank.rank_zero
  AguaLPendingSourceRank.rank_step
  AguaLPendingSourceRank.rank_bound.
