(** The exterior supports are the old ordinary masks plus one
    family with all markers active and a spare outside coordinate.
    Only ordinary masks with a spare coordinate pay a second price. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerFocus WinnerCount
  WindowCount WindowExact.
From Joint Require WindowExactCount PeakCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import MenuMasks.
From Joint Require MarkerSplit.

(** The two all-equal strings removed from the outside block have
    complementary weights. Every remaining bit is set half the time. *)
Lemma interior_stats k : 0<k ->
  NoDup (interior k) /\ length (interior k)=2^k-2 /\
  2*mass (interior k)=k*(2^k-2).
Proof.
  intro pos.
  assert (hit:In (repeat true k) (omit_word false k)).
  { apply retained. split;[apply repeat_length|]. destruct k;[lia|discriminate]. }
  destruct (in_split _ _ hit) as (l & r & cut).
  destruct (erased false k) as [nd [len _]].
  pose proof (proj2 (block false k)) as cost. cbn beta iota in cost.
  unfold choices in cost. rewrite cut in nd,len,cost. apply NoDup_remove in nd as [nd fresh].
  rewrite length_app in len. cbn [length] in len.
  unfold interior. rewrite cut,remove_app,remove_cons,<-remove_app,notin_remove by assumption.
  rewrite mass_app,mass_cons,repeat_weight in cost. cbn beta iota in cost.
  rewrite length_app,mass_app. split;[assumption|]. split;[lia|nia].
Qed.

Lemma extra_mass h k : 0<k -> mass (extra h k)=(1+2*h+k)*(2^k-2).
Proof.
  intro pos. destruct (@interior_stats k pos) as [_ [size value]].
  unfold extra. rewrite !mass_join,!length_join,mass_cons,repeat_weight.
  change (mass []) with 0. change (length (words 1)) with 2. change (mass (words 1)) with 1.
  change (length [repeat true h]) with 1. cbn beta iota. unfold word in *. nia.
Qed.

Definition both h k := join (words 1) (join (interior k) (omit_word true h)).
Lemma overlap h k w : In w (filter (mixed h k) (masks h k)) <-> In w (both h k).
Proof.
  rewrite filter_In,member,mix. unfold both,width,PeakCount.live. rewrite joined.
  split.
  - destruct w as [|b w];[intros [[bad _] _];discriminate|]. cbn [length skipn List.tl].
    intros [[size [live _]] [spare absent]]. exists [b],w. split;[now apply lengths|].
    split;[|reflexivity]. apply joined. exists (firstn k w),(skipn k w).
    rewrite middle,retained,length_firstn,length_skipn,firstn_skipn. repeat split;auto;lia.
  - intros (s & r & one & blocks & ->).
    apply lengths in one. destruct s as [|b [|c s]];try discriminate.
    apply joined in blocks as [v [u [mv [mu ->]]]].
    apply middle in mv as (lv & live & spare). apply retained in mu as [lu absent].
    cbn [app length skipn List.tl]. rewrite length_app,(@split_first v u k lv).
    rewrite skipn_app,lv,Nat.sub_diag,skipn_all2 by lia.
    cbn [app skipn]. repeat split;auto;lia.
Qed.

Lemma surcharges h k : 0<k ->
  length (filter (mixed h k) (masks h k))=2*(2^h-1)*(2^k-2).
Proof.
  intro pos. destruct (@interior_stats k pos) as [nd [size _]].
  transitivity (length (both h k)).
  - apply Nat.le_antisymm;apply NoDup_incl_length.
    + apply NoDup_filter,MenuMasks.unique.
    + intros w. now rewrite overlap.
    + apply (@join_unique _ _ 1);[apply SparseQueries.distinct| |intros;now apply lengths].
      apply (@join_unique _ _ k);[assumption|apply erased|].
      intros w m. now apply middle in m as [-> _].
    + intros w. now rewrite overlap.
  - unfold both. rewrite !length_join. change (length (words 1)) with 2.
    pose proof (proj1 (block true h)). unfold word,choices in *. nia.
Qed.

Lemma add_up h k ws : sum h k ws=mass ws+length (filter (mixed h k) ws).
Proof.
  induction ws as [|w ws ih];[reflexivity|].
  cbn [sum filter]. unfold fee. rewrite mass_cons,ih.
  destruct (mixed h k w);cbn [length];lia.
Qed.

Definition price h k :=
  MarkerSplit.charge h k+h+3+(2^k-2)*(2^(h+1)+2*h+k-1).

Theorem closed h k : 0<k -> total h k=price h k.
Proof.
  intro pos. unfold total,price. rewrite add_up,surcharges by assumption.
  unfold masks. rewrite mass_app,extra_mass by assumption.
  pose proof (WindowExactCount.count h k) as eq.
  change (mass (WindowExactCount.eligible h k)=WindowExactCount.charge h k) in eq.
  rewrite eq. unfold MarkerSplit.charge. pose proof (MarkerSplit.marker_cost h).
  assert (one:1<=2^h) by (change (2^0<=2^h);apply Nat.pow_le_mono_r;lia).
  rewrite Nat.pow_add_r. change (2^1) with 2. nia.
Qed.

Example small : price 1 2=29 /\ price 1 3=83 /\ price 2 2=78.
Proof. repeat split;reflexivity. Qed.

Print Assumptions interior_stats.
Print Assumptions extra_mass.
Print Assumptions overlap.
Print Assumptions surcharges.
Print Assumptions add_up.
Print Assumptions closed.
Print Assumptions small.
