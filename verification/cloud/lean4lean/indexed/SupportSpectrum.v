(** The entire declarative selector spectrum from a table with
    two output evaluations per binary support per recursor. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SupportSample.

Definition profile (J:ranks) (K:width) (rs:list entry) :=
  flat_map (fun nv => row (S (K (fst nv))) (J (fst nv)) (snd nv)) rs.

Definition span qs := fold_right Nat.max 0 (map floor qs).
Definition rank qs k := forallb (hit qs) (seq 0 (Nat.min k (S (span qs)))).
Definition every qs := rank qs (S (span qs)).
Definition total qs := every qs && exitb qs.
Definition test qs v :=
  match ceiling v with Some k => rank qs k | None => total qs end.

Lemma bounded qs q : In q qs -> floor q <= span qs.
Proof.
  unfold span. induction qs as [|a rest ih];cbn;[tauto|].
  intros [<-|m];[lia|specialize (ih m);lia].
Qed.

Lemma persists qs b : span qs <= b -> hit qs (span qs) = true -> hit qs b = true.
Proof.
  intros le h. apply existsb_exists in h as [q [m up]].
  apply existsb_exists. exists q. split;[exact m|].
  unfold crosses_at in *. rewrite andb_true_iff,orb_true_iff,Nat.leb_le,!Nat.ltb_lt in *.
  pose proof (bounded m). lia.
Qed.

Lemma prefix qs k : rank qs k = true <-> forall b, b < k -> hit qs b = true.
Proof.
  unfold rank. rewrite forallb_forall. split.
  - intros ok b le. destruct (le_lt_dec b (span qs)).
    + apply ok,in_seq. lia.
    + apply persists;[lia|]. apply ok,in_seq. lia.
  - intros ok b m. apply ok. apply in_seq in m. lia.
Qed.

Section Test.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let qs := profile J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma cut_iff b : hit qs b = true <-> crosses J rs b.
Proof.
  unfold hit,qs,profile. rewrite existsb_exists. split.
  - intros [q [m up]]. apply in_flat_map in m as [[n v] [m r]]. cbn [fst snd] in r.
    destruct (proj2 ok _ _ m) as [wu wv].
    assert (e : hit (row (S (K n)) (J n) v) b = true) by
      (apply existsb_exists;now exists q).
    apply (row_cut b wu wv) in e as [xs h]. now exists n,v,xs.
  - intros [n [v [xs [m h]]]]. destruct (proj2 ok _ _ m) as [wu wv].
    pose proof (proj2 (row_cut b wu wv) (ex_intro _ xs h)) as e.
    apply existsb_exists in e as [q [r cut]]. exists q. split;[|exact cut].
    apply in_flat_map. now exists (n,v).
Qed.

Lemma escape_iff : exitb qs = true <-> escapes J rs.
Proof.
  unfold exitb,qs,profile. rewrite existsb_exists. split.
  - intros [q [m up]]. apply in_flat_map in m as [[n v] [m r]]. cbn [fst snd] in r.
    destruct (proj2 ok _ _ m) as [wu wv].
    assert (e : exitb (row (S (K n)) (J n) v) = true) by
      (apply existsb_exists;now exists q).
    apply (row_escape wu wv) in e as [xs h]. now exists n,v,xs.
  - intros [n [v [xs [m h]]]]. destruct (proj2 ok _ _ m) as [wu wv].
    pose proof (proj2 (row_escape wu wv) (ex_intro _ xs h)) as e.
    apply existsb_exists in e as [q [r cut]]. exists q. split;[|exact cut].
    apply in_flat_map. now exists (n,v).
Qed.

Theorem at_rank k : rank qs k = true <-> at_number E k.
Proof.
  unfold E. rewrite prefix,(rank_exact ok). setoid_rewrite cut_iff. reflexivity.
Qed.

Theorem all_numbers : every qs = true <-> numerical E.
Proof.
  unfold E,every. rewrite (numerical_iff ok),(all_spec ok),prefix.
  split.
  - intros h b. apply cut_iff. destruct (le_lt_dec b (span qs));[apply h;lia|].
    apply persists;[lia|apply h;lia].
  - intros h b _. apply cut_iff,h.
Qed.

Theorem collapse : total qs = true <-> collapsed E.
Proof.
  unfold E,total,totalb. rewrite (collapse_exact ok). unfold totalb.
  rewrite !andb_true_iff,all_numbers,escape_iff,<- (numerical_iff ok),(escape_spec ok).
  reflexivity.
Qed.

Theorem exact W v : vlevel_wf W v ->
  (test qs v = true <-> equal_selectors E W v).
Proof.
  intro w. unfold test,E. rewrite (selector_spectrum wf w).
  destruct (ceiling v);[apply at_rank|apply collapse].
Qed.
End Test.

Print Assumptions bounded.
Print Assumptions persists.
Print Assumptions prefix.
Print Assumptions cut_iff.
Print Assumptions escape_iff.
Print Assumptions at_rank.
Print Assumptions all_numbers.
Print Assumptions collapse.
Print Assumptions exact.
