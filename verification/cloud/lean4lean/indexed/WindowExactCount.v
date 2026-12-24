(** Exact number of labels with a missing marker, a live outside
    coordinate, and a designated enabled slot, including the signal. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerFocus WinnerCount
  WindowCount WindowExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition eligible h k :=
  join (words 1) (join (omit_word false k) (omit_word true h)).
Definition labels h k := flat_map pairs (eligible h k).

Definition charge h k :=
  let a := choices h in let b := choices k in
  a*b + h*(a-1)*b + k*(b+1)*a.

Lemma admissible h k w : In w (eligible h k) <-> length w = width h k /\ window h k w.
Proof.
  unfold eligible. rewrite joined. unfold window,width. split.
  - intros (s & r & one & blocks & ->).
    apply lengths in one. destruct s as [|b [|c s]];try discriminate.
    apply joined in blocks as [v [u [mv [mu ->]]]].
    apply retained in mv as [lv live],mu as [lu absent].
    cbn [app length skipn List.tl]. rewrite length_app,(@split_first v u k lv).
    rewrite skipn_app,lv,Nat.sub_diag,skipn_all2 by lia.
    cbn [app skipn]. repeat split;auto;lia.
  - destruct w as [|b w];[intros [bad _];discriminate|]. cbn [length skipn List.tl].
    intros [size [absent live]]. exists [b],w. split;[now apply lengths|].
    split;[|reflexivity]. apply joined. exists (firstn k w),(skipn k w).
    rewrite !retained,length_firstn,length_skipn,firstn_skipn. repeat split;auto;lia.
Qed.

Lemma supports h k : length (eligible h k) = 2 * choices h * choices k.
Proof.
  unfold eligible. rewrite !length_join,SparseQueries.count.
  pose proof (proj1 (block true h)) as a. pose proof (proj1 (block false k)) as b.
  unfold word in *. rewrite a,b. change (2^1) with 2. nia.
Qed.

Lemma unique_supports h k : NoDup (eligible h k).
Proof.
  apply (@join_unique _ _ 1);[apply SparseQueries.distinct| |intros;now apply lengths].
  apply (@join_unique _ _ k);[apply erased|apply erased|].
  intros w m. now apply retained in m as [-> _].
Qed.

Lemma listed h k w i :
  In (w,i) (labels h k) <-> length w = width h k /\ window h k w /\ In i (positions w).
Proof. unfold labels. rewrite found,admissible. tauto. Qed.

Lemma unique_labels h k : NoDup (labels h k).
Proof.
  unfold labels. generalize (unique_supports h k). generalize (eligible h k).
  intros ws nd. induction nd as [|w l free nd ih];[constructor|].
  cbn [flat_map]. apply NoDup_app;[apply WinnerCount.unique|assumption|].
  intros [r i] a b. apply member in a as [-> _]. apply found in b. tauto.
Qed.

Theorem count h k : length (labels h k) = charge h k.
Proof.
  change (mass (eligible h k) = charge h k).
  unfold eligible,charge.
  destruct (block true h) as [len_a weight_a].
  destruct (block false k) as [len_b weight_b].
  rewrite !mass_join,!length_join. unfold word in *. rewrite len_a,len_b.
  change (length (words 1)) with 2. change (mass (words 1)) with 1.
  cbn beta iota in weight_a,weight_b.
  rewrite Nat.mul_add_distr_l. nia.
Qed.

Theorem many h k (qs:list (list nat)) (rel:word -> nat -> list nat -> Prop) :
  (forall w i, length w = width h k -> window h k w -> In i (positions w) ->
    exists xs, In xs qs /\ rel w i xs) ->
  (forall w i w' j xs, rel w i xs -> rel w' j xs -> w=w' /\ i=j) ->
  charge h k <= length qs.
Proof.
  intros coverage exclusive. rewrite <-count.
  apply (@WinnerCount.pack _ _ (fun p xs => rel (fst p) (snd p) xs)).
  - apply unique_labels.
  - intros [w i] [r j] xs _ _ a b. cbn [fst snd] in *.
    destruct (exclusive _ _ _ _ _ a b) as [-> ->]. reflexivity.
  - intros [w i] m. apply listed in m as [l [win hit]]. exact (coverage _ _ l win hit).
Qed.

Print Assumptions admissible.
Print Assumptions supports.
Print Assumptions unique_supports.
Print Assumptions listed.
Print Assumptions unique_labels.
Print Assumptions count.
Print Assumptions many.
