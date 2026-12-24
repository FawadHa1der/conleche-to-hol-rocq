(** Count independent alternatives even after excluding two sets of
    masks. Count their intersection twice to avoid any subtraction. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries WinnerFocus WinnerCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition width h := S (h+h).
Definition window (h:nat) (w:word) :=
  skipn (S h) w <> repeat true h /\ firstn h (List.tl w) <> repeat false h.

Definition exceptions h :=
  map (fun r => r ++ repeat true h) (words (S h)) ++
  map (fun r => hd false r :: (repeat false h ++ List.tl r)) (words (S h)).

Lemma exception_count h : length (exceptions h) = 2^(h+2).
Proof.
  unfold exceptions. rewrite length_app,!length_map,SparseQueries.count.
  replace (h+2) with (S (S h)) by lia. cbn [Nat.pow]. lia.
Qed.

Lemma split_window h w : length w = width h -> window h w \/ In w (exceptions h).
Proof.
  intro len. unfold width in len. unfold exceptions. rewrite in_app_iff.
  destruct (list_eq_dec Bool.bool_dec (skipn (S h) w) (repeat true h)) as [eq|ne].
  - right;left. apply in_map_iff. exists (firstn (S h) w). split.
    + rewrite <-eq. apply firstn_skipn.
    + apply lengths. rewrite length_firstn. lia.
  - destruct (list_eq_dec Bool.bool_dec (firstn h (List.tl w)) (repeat false h))
        as [eq|bad];[|now left].
    right;right. destruct w as [|b w];[discriminate|]. cbn [List.tl] in eq.
    apply in_map_iff. exists (b::skipn h w). split.
    + cbn [hd List.tl]. rewrite <-eq,firstn_skipn. reflexivity.
    + apply lengths. cbn [length] in *. rewrite length_skipn. lia.
Qed.

(** Enlarge the observation list with one formal label per discarded
    mask and position. Matching actual observations stays injective
    by the given exclusivity property. *)
Definition observations h (qs:list (list nat)) : list (list nat + word * nat) :=
  map inl qs ++ map inr (list_prod (exceptions h) (seq 0 (width h))).

Lemma observation_count h qs :
  length (observations h qs) = length qs + width h * 2^(h+2).
Proof.
  unfold observations. rewrite length_app,!length_map,length_prod,exception_count,length_seq.
  now rewrite Nat.mul_comm.
Qed.

Definition match_observation (rel:word -> nat -> list nat -> Prop) (t:word * nat)
    (z:list nat + word * nat) :=
  match z with inl xs => rel (fst t) (snd t) xs | inr p => t = p end.

Lemma many h (qs:list (list nat)) (rel:word -> nat -> list nat -> Prop) :
  (forall w i, length w = width h -> window h w -> In i (positions w) ->
    exists xs, In xs qs /\ rel w i xs) ->
  (forall w i w' j xs, rel w i xs -> rel w' j xs -> w=w' /\ i=j) ->
  width h * 2^(width h - 1) <= length qs + width h * 2^(h+2).
Proof.
  intros cover exclusive. rewrite <-WinnerCount.count,<-observation_count.
  apply (@WinnerCount.pack _ _ (match_observation rel)).
  - apply WinnerCount.distinct.
  - intros [w i] [r j] [xs|p] _ _ hit hit';cbn [match_observation fst snd] in *.
    + destruct (exclusive w i r j xs hit hit') as [-> ->]. reflexivity.
    + congruence.
  - intros [w i] m. unfold pool in m. apply found in m as [inside pos].
    apply lengths in inside. destruct (@split_window h w inside) as [win|exc].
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
