(** Counting, without a machine cost model. On the exclusive-pair
    family, the candidate list at cut one is a permutation of the
    Boolean cube under encode. Filtering by actual level comparisons
    therefore counts satisfying assignments, without any multiplicity
    for witnesses, masks or unused slots. *)
From Stdlib Require Import List Arith Lia Bool Sorting.Permutation.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel SharedCNF AffineGuard AffineBox
  AffineSearch AffineSharp AffineReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition table d := candidates (arity d) 2 (wall d) 1.

Lemma length_encode d p t : length (encode d p t) = arity d.
Proof.
  unfold encode,arity. revert p. induction d as [|d ih];intro p; [reflexivity|].
  specialize (ih (fun i => p (S i))). cbn [length values] in *. lia.
Qed.

Lemma cheap_wall d p t k : k <= d -> vlevel_eval (encode d p t) (wall k) <= 1.
Proof.
  induction k as [|k ih];intro le; [cbn;lia|].
  specialize (ih ltac:(lia)). destruct (@get d p t k le) as [a b].
  cbn [wall exclusive vlevel_eval]. rewrite a,b.
  destruct (p k);cbn [negb bit vlevel_imax_nat];lia.
Qed.

Lemma exclusive_slots d xs i : vlevel_eval xs (wall d) <= 1 -> i < d ->
  let a := vlevel_eval xs (pos i) in let b := vlevel_eval xs (neg i) in a+b <= 1.
Proof.
  induction d as [|d ih];intros lo lt; [lia|]. cbn [wall exclusive vlevel_eval] in lo.
  destruct (Nat.eq_dec i d); [subst|apply ih;lia].
  unfold vlevel_imax_nat in lo. destruct (vlevel_eval xs (neg d));lia.
Qed.

Lemma by_pairs d xs p :
  length xs = arity d -> nth 0 xs 0 = 2 ->
  (forall i, i < d ->
    vlevel_eval xs (pos i) = bit (p i) /\ vlevel_eval xs (neg i) = bit (negb (p i))) ->
  xs = encode d p 2.
Proof.
  intros len hd pairs. apply (nth_ext _ _ 0 0); [now rewrite len,length_encode|].
  intros [|j] h; [exact hd|]. rewrite len in h. unfold arity in h.
  destruct (Nat.Even_or_Odd j) as [[i e]|[i e]].
  - replace j with (i+i) by lia.
    exact (eq_trans (proj1 (pairs i ltac:(lia))) (eq_sym (proj1 (@get d p 2 i ltac:(lia))))).
  - replace j with (S (i+i)) by lia.
    exact (eq_trans (proj2 (pairs i ltac:(lia))) (eq_sym (proj2 (@get d p 2 i ltac:(lia))))).
Qed.

(** Raising a Boolean code under the input bound has no freedom left
    in any coordinate. The saturating corner must be the code itself. *)
Theorem represented d p : In (encode d p 2) (table d).
Proof.
  destruct (enumerate (encode d p 2) (wall d)) as [z [m [cv rec]]].
  set (xs := corner (arity d) z 2 (wall d) 1).
  assert (mem : In xs (table d)) by (apply in_map_iff;exists z;auto).
  destruct (greatest (arity d) 2 rec cv (cheap_wall p 2 (le_n d))) as [lo hi].
  change (vlevel_eval xs (wall d) <= 1) in lo. fold xs in hi.
  assert (eq : xs = encode d p 2).
  { apply by_pairs.
    - apply dimension.
    - specialize (hi 0 (Nat.lt_0_succ _)).
      change (2 <= nth 0 xs 0) in hi.
      pose proof (@corner_bound (arity d) z 2 (wall d) 1) as cap. fold xs in cap.
      rewrite Forall_forall in cap. specialize (cap _ (@nth_In nat 0 xs 0 ltac:(unfold xs;rewrite dimension;unfold arity;lia))). lia.
    - intros i le. pose proof (exclusive_slots lo le) as bound. cbv zeta in bound.
      destruct (@get d p 2 i le) as [a b].
      pose proof (hi (S (i+i)) ltac:(unfold arity;lia)) as l.
      pose proof (hi (S (S (i+i))) ltac:(unfold arity;lia)) as r.
      change (Nat.min (vlevel_eval (encode d p 2) (pos i)) 2 <= vlevel_eval xs (pos i)) in l.
      change (Nat.min (vlevel_eval (encode d p 2) (neg i)) 2 <= vlevel_eval xs (neg i)) in r.
      rewrite a in l. rewrite b in r. destruct (p i);cbn [bit negb] in *;lia. }
  now rewrite <- eq.
Qed.

Fixpoint cube d : list (list bool) :=
  match d with
  | 0 => [[]]
  | S i => let bs := cube i in map (cons true) bs ++ map (cons false) bs
  end.

Lemma cube_card d : length (cube d) = 2 ^ d.
Proof.
  induction d as [|d ih]; [reflexivity|]. cbn [cube].
  rewrite length_app,!length_map,ih,Nat.pow_succ_r by lia. lia.
Qed.

Lemma cube_exact d bs : In bs (cube d) <-> length bs = d.
Proof.
  revert bs. induction d as [|d ih].
  - intros [|b bs];cbn;intuition discriminate.
  - intro bs. cbn [cube]. rewrite in_app_iff,!in_map_iff. split.
    + intros [[cs [<- m]]|[cs [<- m]]];cbn [length];f_equal;now apply ih.
    + destruct bs as [|b bs]; [discriminate|]. cbn [length]. intro h.
      assert (m : In bs (cube d)) by (apply ih;lia).
      destruct b; [left|right];now exists bs.
Qed.

Lemma injective_map {A B:Type} (f:A -> B) ls : NoDup ls ->
  (forall x y, In x ls -> In y ls -> f x = f y -> x = y) -> NoDup (map f ls).
Proof.
  induction 1 as [|x ls n _ ih];intro h; [constructor|]. constructor.
  - intro m. apply in_map_iff in m. destruct m as [y [e m]].
    apply n. rewrite (h x y (or_introl eq_refl) (or_intror m) (eq_sym e)). exact m.
  - apply ih. intros a b m k. apply h;now right.
Qed.

Lemma cube_unique d : NoDup (cube d).
Proof.
  induction d as [|d ih]; [repeat constructor;cbn;auto|].
  cbn [cube]. apply NoDup_app.
  - apply injective_map; [exact ih|congruence].
  - apply injective_map; [exact ih|congruence].
  - intros x a b. apply in_map_iff in a,b. destruct a as [l [<- _]], b as [r [e _]]. discriminate.
Qed.

Definition assign (bs:list bool) i := nth i bs false.
Definition code d bs := encode d (assign bs) 2.

Lemma distinct d : NoDup (map (code d) (cube d)).
Proof.
  apply injective_map; [apply cube_unique|]. intros bs cs m n e.
  apply cube_exact in m,n. apply (nth_ext _ _ false false); [lia|].
  intros i lt. destruct (@get d (assign bs) 2 i ltac:(lia)) as [l _].
  destruct (@get d (assign cs) 2 i ltac:(lia)) as [r _].
  unfold code in e. rewrite e,r in l.
  change (assign bs i = assign cs i).
  destruct (assign bs i),(assign cs i);cbn [bit] in *;congruence.
Qed.

Theorem cube_permutation d : Permutation (map (code d) (cube d)) (table d).
Proof.
  apply NoDup_Permutation_bis; [apply distinct| |].
  - unfold table. rewrite candidate_count,guard_count,length_map,cube_card. apply le_n.
  - intros xs m. apply in_map_iff in m. destruct m as [bs [<- _]]. apply represented.
Qed.

Definition sat f bs :=
  forallb (fun c => existsb (fun l => Bool.eqb (assign bs (fst l)) (snd l)) c) f.

Lemma sat_exact f bs : sat f bs = true <-> SharedCNF.holds (assign bs) f.
Proof.
  unfold sat,SharedCNF.holds. rewrite forallb_forall. split;intros h c m.
  - specialize (h c m). apply existsb_exists in h as [l [p q]].
    exists l. split; [exact p|now apply Bool.eqb_true_iff].
  - destruct (h c m) as [l [p q]]. apply existsb_exists.
    exists l. split; [exact p|now apply Bool.eqb_true_iff].
Qed.

Lemma decode_code d p t i : i < d -> decode (encode d p t) i = p i.
Proof.
  intro lt. unfold decode. rewrite (proj1 (@get d p t i lt)). now destruct (p i).
Qed.

Definition crosses_one d f := test (Some 1) (wall d) (output f).

Lemma comparison d f bs : scoped d f -> crosses_one d f (code d bs) = sat f bs.
Proof.
  intro sc. assert (e : crosses_one d f (code d bs) = true <-> sat f bs = true).
  { unfold crosses_one,code. rewrite test_exact,sat_exact. cbn [holds].
    split.
    - intros [lo hi]. unfold output in hi. cbn [vlevel_eval] in hi.
      pose proof (extract sc (xs:=encode d (assign bs) 2)
        ltac:(pose proof (dormant lo);lia)) as h.
      intros c m. destruct (h c m) as [l [n q]].
      exists l. split; [exact n|]. now rewrite (decode_code _ _ (sc _ m _ n)) in q.
    - intro h. split; [apply cheap_wall,le_n|].
      pose proof (signal 2 sc h). unfold output. cbn [vlevel_eval]. lia. }
  destruct (crosses_one d f (code d bs)), (sat f bs);intuition congruence.
Qed.

Lemma filter_permute {A:Type} (f:A -> bool) xs ys :
  Permutation xs ys -> Permutation (filter f xs) (filter f ys).
Proof.
  induction 1; cbn [filter]; [constructor| | |].
  - destruct (f x);auto.
  - destruct (f x),(f y);[apply perm_swap|reflexivity|reflexivity|reflexivity].
  - eapply Permutation_trans; eauto.
Qed.

Theorem parsimonious d f : scoped d f ->
  Permutation (filter (crosses_one d f) (table d))
    (map (code d) (filter (sat f) (cube d))).
Proof.
  intro sc. eapply Permutation_trans.
  - apply filter_permute,Permutation_sym,cube_permutation.
  - induction (cube d) as [|x xs ih]; [constructor|].
    cbn [filter map]. rewrite (comparison x sc). destruct (sat f x); [now apply perm_skip|exact ih].
Qed.

Corollary exact_count d f : scoped d f ->
  length (filter (crosses_one d f) (table d)) = length (filter (sat f) (cube d)).
Proof.
  intro sc. rewrite (Permutation_length (parsimonious sc)),length_map. reflexivity.
Qed.

Print Assumptions length_encode.
Print Assumptions cheap_wall.
Print Assumptions exclusive_slots.
Print Assumptions by_pairs.
Print Assumptions represented.
Print Assumptions cube_card.
Print Assumptions cube_exact.
Print Assumptions injective_map.
Print Assumptions cube_unique.
Print Assumptions distinct.
Print Assumptions cube_permutation.
Print Assumptions sat_exact.
Print Assumptions decode_code.
Print Assumptions comparison.
Print Assumptions filter_permute.
Print Assumptions parsimonious.
Print Assumptions exact_count.
