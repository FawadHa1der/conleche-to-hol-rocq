(** Sharpness of the number of additions, even comparing two single
    recursors differing only in one constant output level. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed Spectrum Escape Unbounded LimitDecl
  MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum SharedContext
  Eventual FibreLevel MultiMark CutViewContext.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition one : width := fun _ => 0.

Lemma bound x v : vlevel_eval [x] v <= x + depth v.
Proof.
  induction v;cbn [vlevel_eval depth];try lia.
  - unfold vlevel_imax_nat. destruct (vlevel_eval [x] v2);lia.
  - destruct n as [|[|n]];cbn;lia.
Qed.

(** A unary recursor that both escapes and crosses zero already
    crosses every numerical cut. *)
Lemma alone u v xs ys :
  vlevel_wf 1 u -> vlevel_wf 1 v -> gap u v xs -> leap u v 0 ys ->
  forall b, exists zs, leap u v b zs.
Proof.
  intros wu wv high [low _] b.
  assert (h : vlevel_eval [hd 0 xs] u + depth v < vlevel_eval [hd 0 xs] v).
  { unfold gap in high. now rewrite <- (first_entry wu), <- (first_entry wv). }
  pose proof (bound (hd 0 xs) v) as le.
  assert (positive : 0 < hd 0 xs) by lia.
  rewrite (positive_formula wu positive) in h.
  destruct (classify u) as [i|i] eqn:c; [|lia].
  pose proof (ceiling_spec u) as f. rewrite ceiling_classify,c in f.
  rewrite f in low.
  pose proof (ceiling_spec v) as g. destruct (ceiling v) as [j|].
  - pose proof (bound 0 v) as l. rewrite g in l,h. lia.
  - destruct (g (S b)) as [zs t]. exists zs. unfold leap. rewrite f. lia.
Qed.

Lemma dormant J rs :
  ~ crosses J rs 0 -> ~ escapes J rs ->
  forall L ts, length ts <= 1 -> keeps J L rs -> valid L one (ts ++ rs) ->
  (test (world L one (ts ++ rs)) <-> escapes L ts /\ crosses L ts 0).
Proof.
  intros no stuck L ts len keep ok. unfold test.
  rewrite (bottom_sort_test (VEnvDeclsWF_to_VEnvWF (trace ok))), (total ok).
  unfold escapes,crosses. rewrite (added ts _ keep). split.
  - intros [all esc]. specialize (all 0). rewrite (added ts _ keep) in all.
    unfold crosses in no. unfold escapes in stuck. tauto.
  - intros [esc at0]. split;[|now left]. intro b. apply (added ts _ keep). left.
    destruct ts as [|[n v] [|x ts]]; [destruct esc as [? [? [? [[] _]]]]| |cbn in len;lia].
    destruct esc as [n' [v' [xs [[e|[]] h]]]]. injection e as <- <-.
    destruct at0 as [n' [v' [ys [[e|[]] t]]]]. injection e as <- <-.
    destruct (proj2 ok n v (or_introl eq_refl)) as [wu wv].
    destruct (alone wu wv h t b) as [zs q]. exists n,v,zs. now split; [left|].
Qed.

Definition input : ranks := fun _ => strat_numeral 1.
Definition row k : list entry := [(nameF, strat_numeral k)].

Lemma row_ok k : valid input one (row k).
Proof.
  split.
  - cbn [row map fst]. repeat first [apply NoDup_cons | apply NoDup_nil |
      solve [cbn; intuition discriminate]].
  - intros n v [e|[]]. injection e as <- <-.
    split;apply (vlevel_wf_mono _ (Nat.le_0_l 1)),strat_numeral_wf.
Qed.

Lemma row_low k : ~ crosses input (row k) 0.
Proof. intros [n [v [xs [_ [lo _]]]]]. unfold input in lo. rewrite strat_numeral_eval in lo. lia. Qed.

Lemma row_no_escape k : ~ escapes input (row k).
Proof.
  intros [n [v [xs [[e|[]] h]]]]. injection e as <- <-.
  assert (d : depth (strat_numeral k) = k) by (clear h; induction k;cbn;congruence).
  unfold gap in h. rewrite d,strat_numeral_eval in h. lia.
Qed.

Theorem sharp :
  valid input one (row 1) /\ valid input one (row 2) /\
  stable input one (row 1) (row 2) 1 /\ ~ stable input one (row 1) (row 2) 2.
Proof.
  split;[apply row_ok|]. split;[apply row_ok|]. split.
  - intros L ts len keep1 keep2 a b.
    rewrite (dormant (@row_low _) (@row_no_escape _) len keep1 a),
      (dormant (@row_low _) (@row_no_escape _) len keep2 b). reflexivity.
  - intro h. apply (two_exact (row_ok 1) (row_ok 2)) in h.
    assert (x : crosses input (row 2) 1).
    { exists nameF,(strat_numeral 2),[]. split; [now left|]. split; apply le_n. }
    destruct (proj2 (proj1 h 1) x) as [n [v [xs [[e|[]] [_ hi]]]]].
    injection e as <- <-. cbn in hi. lia.
Qed.

Print Assumptions bound.
Print Assumptions alone.
Print Assumptions dormant.
Print Assumptions row_ok.
Print Assumptions row_low.
Print Assumptions row_no_escape.
Print Assumptions sharp.
