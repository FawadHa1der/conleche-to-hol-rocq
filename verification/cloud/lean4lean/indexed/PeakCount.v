(** Keep the signal bit and the marker block unrestricted. Only the
    outside block must have a live bit. Count every enabled winning
    position in these masks and in the independent marker-only pool. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries WinnerFocus WinnerCount WinnerLower
  WindowCount WindowExact.
From Joint Require WindowExactCount MarkerCount MarkerSplit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition live (h k:nat) (w:word) := firstn k (List.tl w) <> repeat false k.
Definition masks h k := join (words 1) (join (omit_word false k) (words h)).
Definition labels h k : list (word*nat) := flat_map pairs (masks h k).
Definition tickets h k : list MarkerCount.tag :=
  map (fun z=>(true,z)) (labels h k) ++ map (fun z=>(false,z)) (pool h).
Definition price h k :=
  width h k * 2^(width h k-1) - (h+1)*2^h + h*2^(h-1).

Lemma masks_spec h k w : In w (masks h k) <-> length w = width h k /\ live h k w.
Proof.
  unfold masks,live,width. rewrite joined. split.
  - intros (s & r & one & blocks & ->).
    apply lengths in one. destruct s as [|b [|c s]];try discriminate.
    apply joined in blocks as [v [u [mv [mu ->]]]].
    apply retained in mv as [lv ne]. apply lengths in mu.
    cbn [app length List.tl]. rewrite length_app,(@split_first v u k lv). split;[lia|exact ne].
  - destruct w as [|b w];[intros [bad _];discriminate|]. cbn [length List.tl].
    intros [len ne]. exists [b],w. split;[now apply lengths|].
    split;[|reflexivity]. apply joined. exists (firstn k w),(skipn k w).
    rewrite retained,lengths,length_firstn,length_skipn,firstn_skipn. repeat split;auto;lia.
Qed.

Lemma listed h k w i : In (w,i) (labels h k) <->
  length w = width h k /\ live h k w /\ In i (positions w).
Proof. unfold labels. rewrite found,masks_spec. tauto. Qed.

Lemma member h k b w i : In (b,(w,i)) (tickets h k) <->
  if b then length w = width h k /\ live h k w /\ In i (positions w)
       else length w = h /\ In i (positions w).
Proof.
  unfold tickets. rewrite in_app_iff,!in_map_iff.
  destruct b;split.
  - intros [[p [eq m]]|[p [bad _]]];[injection eq as ->;now apply listed|discriminate].
  - intro m. left. exists (w,i). split;[reflexivity|now apply listed].
  - intros [[p [bad _]]|[p [eq m]]];[discriminate|injection eq as ->].
    unfold pool in m. now rewrite found,lengths in m.
  - intro m. right. exists (w,i). split;[reflexivity|]. unfold pool. now rewrite found,lengths.
Qed.

Lemma unique_labels h k : NoDup (labels h k).
Proof.
  assert (nd : NoDup (masks h k)).
  { apply (@join_unique _ _ 1);[apply SparseQueries.distinct| |intros;now apply lengths].
    apply (@join_unique _ _ k);[apply erased|apply SparseQueries.distinct|].
    intros w m. now apply retained in m as [-> _]. }
  unfold labels. induction nd as [|w l free nd ih];[constructor|].
  cbn [flat_map]. apply NoDup_app;[apply WinnerCount.unique|assumption|].
  intros [r i] a b. apply WinnerCount.member in a as [-> _]. apply found in b. tauto.
Qed.

Lemma distinct h k : NoDup (tickets h k).
Proof.
  assert (lift : forall (b:bool) (xs:list (word*nat)), NoDup xs -> NoDup (map (fun z=>(b,z)) xs)).
  { intros b xs nd. induction nd;cbn;constructor;auto.
    intro bad. apply in_map_iff in bad as [z [eq hit]]. congruence. }
  unfold tickets. apply NoDup_app.
  - apply lift,unique_labels.
  - apply lift,WinnerCount.distinct.
  - intros t a b. apply in_map_iff in a as [x [<- _]],b as [y [bad _]]. discriminate.
Qed.

Lemma labels_cost h k :
  length (labels h k) + (h+1)*2^h = width h k * 2^(width h k-1).
Proof.
  change (mass (masks h k) + (h+1)*2^h = width h k * 2^(width h k-1)).
  unfold masks,width. rewrite !mass_join,!length_join.
  change (length (words 1)) with 2. change (mass (words 1)) with 1.
  assert (cost : mass (words h) = h*2^(h-1)) by apply WinnerCount.count.
  rewrite cost,SparseQueries.count.
  destruct (block false k) as [len weight]. cbn beta iota in weight.
  pose proof (proj1 (proj2 (erased false k))) as pow.
  unfold word in *. rewrite len in *. replace (S (h+k)-1) with (h+k) by lia.
  rewrite Nat.pow_add_r,<-pow.
  assert (twice : 2*(h*2^(h-1)) = h*2^h).
  { destruct h as [|h];[reflexivity|].
    replace (S h-1) with h by lia. rewrite Nat.pow_succ_r by lia. nia. }
  rewrite Nat.add_1_r in weight. nia.
Qed.

Theorem count h k : length (tickets h k) = price h k.
Proof.
  unfold tickets,price. rewrite length_app,!length_map,WinnerCount.count,<-labels_cost. lia.
Qed.

Lemma prev h k : MarkerSplit.charge h k <= price h k.
Proof.
  unfold MarkerSplit.charge. rewrite <-MarkerCount.count,<-count.
  apply NoDup_incl_length;[apply MarkerCount.distinct|].
  intros [b [w i]] m. apply member. apply MarkerCount.listed in m.
  destruct b.
  - apply WindowExactCount.listed in m. unfold window in m. unfold live. tauto.
  - apply WinnerLower.label in m. tauto.
Qed.

(** At a fixed width, only the marker count affects the deficit.
    Each additional marker strictly increases it. *)
Lemma deficit h k : 0 < h ->
  price h k + (h+2)*2^(h-1) = width h k * 2^(width h k-1).
Proof.
  intro pos. unfold price. rewrite <-labels_cost.
  assert (twice : 2^h = 2*2^(h-1)).
  { rewrite <-Nat.pow_succ_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma gain h k : 0 < h ->
  price h k + 1 + h = MarkerSplit.charge h k + (1+h+h+k)*2^k.
Proof.
  intro pos. pose proof (@deficit h k pos) as a.
  pose proof (@MarkerSplit.deficit h k pos) as b.
  unfold width in a. replace (S (h+k)-1) with (h+k) in a by lia. lia.
Qed.

Lemma strict h k : 0 < h -> MarkerSplit.charge h k < price h k.
Proof.
  intro pos. pose proof (@gain h k pos).
  assert (one : 1 <= 2^k) by (change (2^0 <= 2^k);apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

Theorem best h k r : 1 < h -> h+k = 1+r -> price h k < price 1 r.
Proof.
  intros pos same. pose proof (@deficit h k ltac:(lia)) as a.
  pose proof (@deficit 1 r ltac:(lia)) as b.
  unfold width in a,b. rewrite same in a.
  change ((1+2)*2^(1-1)) with 3 in b.
  assert (one : 1 <= 2^(h-1))
    by (change (2^0 <= 2^(h-1));apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

Print Assumptions masks_spec.
Print Assumptions listed.
Print Assumptions member.
Print Assumptions unique_labels.
Print Assumptions distinct.
Print Assumptions labels_cost.
Print Assumptions count.
Print Assumptions prev.
Print Assumptions deficit.
Print Assumptions gain.
Print Assumptions strict.
Print Assumptions best.
