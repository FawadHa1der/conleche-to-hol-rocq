(** A single fresh unary row can test the initial segment of crossed
    cuts. Without escape in the base it can learn nothing more. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import StratChain StratClosed Spectrum Escape Unbounded LimitDecl
  MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum SharedContext
  Eventual FibreLevel MultiMark CutViewContext CutViewSharp ProbeOne.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition initial J rs k := forall b, b < k -> crosses J rs b.
Definition observations J K rs ss :=
  (escapes J rs <-> escapes J ss) /\
  (forall k, initial J rs k <-> initial J ss k) /\
  (spare K rs ss \/ escapes J rs -> profile J rs ss).

Lemma tail_test J rs u v k :
  (exists xs, gap u v xs) ->
  (forall b, (exists xs, leap u v b xs) <-> k <= b) ->
  (summary J rs u v <-> initial J rs k).
Proof.
  intros esc tail. split.
  - intros [all _] b lt. specialize (all b). rewrite tail in all. destruct all;[lia|assumption].
  - intros h. split;[|now left]. intro b. rewrite tail. destruct (Nat.le_gt_cases k b);auto.
Qed.

Lemma read_initial J rs k :
  summary J rs (strat_numeral k) a <-> initial J rs k.
Proof.
  apply tail_test.
  - exists [S k]. unfold gap. rewrite strat_numeral_eval. cbn. lia.
  - intro b. split.
    + intros [xs [p _]]. now rewrite strat_numeral_eval in p.
    + intro h. exists [S b]. split;[now rewrite strat_numeral_eval|apply le_n].
Qed.

Lemma unary_tail u v : vlevel_wf 1 u -> vlevel_wf 1 v ->
  (exists xs, gap u v xs) -> exists k, forall b, (exists xs, leap u v b xs) <-> k <= b.
Proof.
  intros wu wv [xs high].
  assert (h : vlevel_eval [hd 0 xs] u + depth v < vlevel_eval [hd 0 xs] v).
  { unfold gap in high. now rewrite <- (first_entry wu), <- (first_entry wv). }
  pose proof (bound (hd 0 xs) v) as le.
  assert (positive : 0 < hd 0 xs) by lia.
  rewrite (positive_formula wu positive) in h.
  destruct (classify u) as [i|i] eqn:c; [|lia].
  pose proof (ceiling_spec u) as f. rewrite ceiling_classify,c in f.
  pose proof (ceiling_spec v) as g. destruct (ceiling v) as [j|].
  - pose proof (bound 0 v) as l. rewrite g in l,h. lia.
  - exists i. intro b. split.
    + intros [ys [lo _]]. now rewrite f in lo.
    + intro lo. destruct (g (S b)) as [zs t]. exists zs. unfold leap. rewrite f. lia.
Qed.

Lemma unused_row L K rs c v : valid L K ([(c,v)] ++ rs) -> unused c rs.
Proof.
  intros [nd _]. cbn [app map fst] in nd. rewrite !NoDup_cons_iff in nd.
  unfold unused. cbn [In] in *. intuition congruence.
Qed.

Lemma unary_same J rs ss u v : vlevel_wf 1 u -> vlevel_wf 1 v ->
  ~ escapes J rs -> ~ escapes J ss ->
  (forall k, initial J rs k <-> initial J ss k) ->
  (summary J rs u v <-> summary J ss u v).
Proof.
  intros x y r s p.
  assert (f : (exists xs, gap u v xs) -> (summary J rs u v <-> summary J ss u v)).
  { intro g. destruct (unary_tail x y g) as [k t]. rewrite (@tail_test J rs u v k g t),(@tail_test J ss u v k g t). apply p. }
  split;intro h;destruct (proj2 h) as [g|e];[now apply (f g)|contradiction|now apply (f g)|contradiction].
Qed.

Theorem characterization J K rs ss : valid J K rs -> valid J K ss ->
  (stable J K rs ss 1 <-> observations J K rs ss).
Proof.
  intros r s. split.
  - intro h. split;[exact (flag r s h)|]. split;[|intro a';now apply (one_exact r s a')].
    intro k. destruct (fresh rs ss) as [c [f g]].
    rewrite <- !read_initial. exact (@query _ _ _ _ r s h c (strat_numeral k) a f g
      (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf k)) (Nat.lt_0_succ _)).
  - intros [e [p full]].
    destruct (escapeb J K rs) eqn:d.
    { apply stable_all,full. right. now apply (escape_spec r). }
    assert (no : ~ escapes J rs) by (intro bad; apply (escape_spec r) in bad;congruence).
    assert (no' : ~ escapes J ss) by tauto.
    intros L ts len left right lr ls.
    destruct ts as [|[c v] [|x ts]];[| |cbn in len;lia].
    + unfold test. rewrite (bottom_sort_test (VEnvDeclsWF_to_VEnvWF (trace lr))),
        (bottom_sort_test (VEnvDeclsWF_to_VEnvWF (trace ls))), (total lr), (total ls).
      unfold escapes in *. rewrite (added [] _ left),(added [] _ right).
      assert (nil : ~ witness L [] gap) by (intros [? [? [? [[] _]]]]).
      tauto.
    + destruct (Nat.eq_dec (K c) 0) as [z|nz].
      * rewrite (@result J L K rs c v left lr),(@result J L K ss c v right ls).
        destruct (proj2 lr c v (or_introl eq_refl)) as [x y]. rewrite z in x,y.
        exact (unary_same x y no no' p).
      * assert (a' : spare K rs ss).
        { exists c. split;[exact (unused_row lr)|]. split;[exact (unused_row ls)|lia]. }
        exact (@stable_all _ _ _ _ 1 (full (or_introl a')) _ _ len left right lr ls).
Qed.

Print Assumptions tail_test.
Print Assumptions read_initial.
Print Assumptions unary_tail.
Print Assumptions unused_row.
Print Assumptions unary_same.
Print Assumptions characterization.
