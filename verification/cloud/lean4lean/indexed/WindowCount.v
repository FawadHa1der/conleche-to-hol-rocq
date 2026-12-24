(** Count independent alternatives even after excluding two sets of
    masks. Count their intersection twice to avoid any subtraction. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries WinnerFocus WinnerCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition width h k := S (h+k).
Definition window (h k:nat) (w:word) :=
  skipn (S k) w <> repeat true h /\ firstn k (List.tl w) <> repeat false k.

Definition exceptions h k :=
  map (fun r => r ++ repeat true h) (words (S k)) ++
  map (fun r => hd false r :: (repeat false k ++ List.tl r)) (words (S h)).

Lemma exception_count h k : length (exceptions h k) = (2^(S k) + 2^(S h)).
Proof.
  unfold exceptions. rewrite length_app,!length_map,!SparseQueries.count. reflexivity.
Qed.

Lemma split_window h k w : length w = width h k -> window h k w \/ In w (exceptions h k).
Proof.
  intro len. unfold width in len. unfold exceptions. rewrite in_app_iff.
  destruct (list_eq_dec Bool.bool_dec (skipn (S k) w) (repeat true h)) as [eq|ne].
  - right;left. apply in_map_iff. exists (firstn (S k) w). split.
    + rewrite <-eq. apply firstn_skipn.
    + apply lengths. rewrite length_firstn. lia.
  - destruct (list_eq_dec Bool.bool_dec (firstn k (List.tl w)) (repeat false k))
        as [eq|bad];[|now left].
    right;right. destruct w as [|b w];[discriminate|]. cbn [List.tl] in eq.
    apply in_map_iff. exists (b::skipn k w). split.
    + cbn [hd List.tl]. rewrite <-eq,firstn_skipn. reflexivity.
    + apply lengths. cbn [length] in *. rewrite length_skipn. lia.
Qed.

(** Enlarge the observation list with one formal label per discarded
    mask and position. Matching actual observations stays injective
    by the given exclusivity property. *)
Definition observations h k (qs:list (list nat)) : list (list nat + word * nat) :=
  map inl qs ++ map inr (list_prod (exceptions h k) (seq 0 (width h k))).

Lemma observation_count h k qs :
  length (observations h k qs) = length qs + width h k * (2^(S k) + 2^(S h)).
Proof.
  unfold observations. rewrite length_app,!length_map,length_prod,exception_count,length_seq.
  now rewrite Nat.mul_comm.
Qed.

Definition match_observation (rel:word -> nat -> list nat -> Prop) (t:word * nat)
    (z:list nat + word * nat) :=
  match z with inl xs => rel (fst t) (snd t) xs | inr p => t = p end.

Lemma many h k (qs:list (list nat)) (rel:word -> nat -> list nat -> Prop) :
  (forall w i, length w = width h k -> window h k w -> In i (positions w) ->
    exists xs, In xs qs /\ rel w i xs) ->
  (forall w i w' j xs, rel w i xs -> rel w' j xs -> w=w' /\ i=j) ->
  width h k * 2^(width h k - 1) <= length qs + width h k * (2^(S k) + 2^(S h)).
Proof.
  intros cover exclusive. rewrite <-WinnerCount.count,<-observation_count.
  apply (@WinnerCount.pack _ _ (match_observation rel)).
  - apply WinnerCount.distinct.
  - intros [w i] [r j] [xs|p] _ _ hit hit';cbn [match_observation fst snd] in *.
    + destruct (exclusive w i r j xs hit hit') as [-> ->]. reflexivity.
    + congruence.
  - intros [w i] m. unfold pool in m. apply found in m as [inside pos].
    apply lengths in inside. destruct (@split_window h k w inside) as [win|exc].
    + destruct (cover w i inside win pos) as [xs [hit ok]].
      exists (inl xs). split;[|exact ok].
      apply in_app_iff. left. apply in_map. exact hit.
    + exists (inr (w,i)). split;[|reflexivity]. apply in_app_iff. right.
      apply in_map,in_prod;[exact exc|]. apply in_seq.
      pose proof (WinnerFocus.size pos). lia.
Qed.

Print Assumptions exception_count.
Print Assumptions split_window.
Print Assumptions observation_count.
Print Assumptions many.
