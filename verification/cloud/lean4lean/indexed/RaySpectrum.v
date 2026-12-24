(** Replace the cut-dependent search in SharedSpectrum with a single
    table of cut intervals. It computes the same Boolean decisions. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical MultiDecl FlexDecl
  SharedDecl SharedLevel SharedSearch SharedSpectrum LevelTable.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition cache (J:ranks) (K:width) (rs:list entry) :=
  flat_map (fun nv => table (S (K (fst nv))) (J (fst nv)) (snd nv)) rs.
Definition complete data n := forallb (fun b => hits b data) (seq 0 n).
Definition total data n := complete data n && unbounded data.
Definition decide data n u :=
  match ceiling u with
  | Some k => complete data (Nat.min k n)
  | None => total data n
  end.

Lemma search J K rs test :
  existsb test (cache J K rs) = true <->
  exists n v, In (n,v) rs /\ existsb test (table (S (K n)) (J n) v) = true.
Proof.
  unfold cache. rewrite existsb_exists. split.
  - intros [a [m hit]]. apply in_flat_map in m as [[n v] [p q]].
    exists n,v. split;[exact p|]. apply existsb_exists. now exists a.
  - intros (n & v & p & h). apply existsb_exists in h as [a [q hit]].
    exists a. split;[|exact hit]. apply in_flat_map. now exists (n,v).
Qed.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let data := cache J K rs.

Theorem cuts b : hits b data = crossb J K rs b.
Proof.
  apply Bool.eq_true_iff_eq. rewrite (cross_spec ok). unfold hits,data.
  rewrite search. split.
  - intros (n & v & mem & result). destruct (proj2 ok _ _ mem) as [p q].
    destruct (proj1 (crossing p q b) result) as [xs leap]. now exists n,v,xs.
  - intros (n & v & xs & mem & leap). destruct (proj2 ok _ _ mem) as [p q].
    exists n,v. split;[assumption|]. apply (crossing p q b). now exists xs.
Qed.

Theorem symbolic : unbounded data = escapeb J K rs.
Proof.
  apply Bool.eq_true_iff_eq. rewrite (escape_spec ok). unfold unbounded,data.
  rewrite search. split.
  - intros (n & v & mem & result). destruct (proj2 ok _ _ mem) as [p q].
    destruct (proj1 (escape_test p q) result) as [xs gap]. now exists n,v,xs.
  - intros (n & v & xs & mem & gap). destruct (proj2 ok _ _ mem) as [p q].
    exists n,v. split;[assumption|]. apply (escape_test p q). now exists xs.
Qed.

Lemma prefix n :
  complete data n = forallb (crossb J K rs) (seq 0 n).
Proof.
  apply Bool.eq_true_iff_eq. unfold complete. rewrite !forallb_forall.
  split;intros test b m;specialize (test b m);now rewrite cuts in *.
Qed.

Theorem collapse :
  collapsed (world J K rs) <-> total data (S (limit rs)) = true.
Proof. unfold total. rewrite prefix,symbolic. exact (collapse_exact ok). Qed.

Theorem selectors W u : vlevel_wf W u ->
  (equal_selectors (world J K rs) W u <-> decide data (S (limit rs)) u = true).
Proof.
  intro wf. rewrite (exact_test ok wf). unfold decide,passes,reaches,total,totalb,allb.
  destruct (ceiling u);rewrite prefix,?symbolic;reflexivity.
Qed.
End Block.

Print Assumptions search.
Print Assumptions cuts.
Print Assumptions symbolic.
Print Assumptions prefix.
Print Assumptions collapse.
Print Assumptions selectors.
