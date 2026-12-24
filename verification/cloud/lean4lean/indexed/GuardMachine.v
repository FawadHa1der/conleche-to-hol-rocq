(** Query only the unknown input. The output level and the threshold are
    public, so their part of each test can be computed before any answer.
    Even after a hit the same fixed batch is queried in full. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel HiddenModel HiddenCount WindowCount MarkerWorld.
From Joint Require MarkerLower.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint scan v b (qs:list (list nat)) seen : machine (length qs) :=
  match qs with
  | [] => stop seen
  | xs::rest => query xs (fun y =>
      scan v b rest (seen || ((y <=? b) && (b <? vlevel_eval xs v))))
  end.

Lemma fixed v b qs seen u : transcript (scan v b qs seen) u = qs.
Proof. revert seen. induction qs;intro seen;cbn;[reflexivity|now rewrite IHqs]. Qed.

Lemma scanned v b qs seen u : run (scan v b qs seen) u = true <->
  seen = true \/ exists xs, In xs qs /\ leap u v b xs.
Proof.
  revert seen. induction qs as [|xs qs ih];intro seen.
  - cbn. firstorder.
  - cbn [scan run In]. rewrite ih, orb_true_iff, andb_true_iff, Nat.leb_le, Nat.ltb_lt.
    split.
    + intros [[s|hit]|[ys [m hit]]];[now left| |].
      * right. exists xs. split;[now left|exact hit].
      * right. exists ys. split;[now right|exact hit].
    + intros [s|[ys [[<-|m] hit]]];[now left;left|left;right;exact hit|].
      right. exists ys. auto.
Qed.

Theorem cut h k qs : exists a : machine (length qs), forall u,
  run a u = true <-> exists xs, In xs qs /\ leap u (MarkerWorld.out h k) (S (width h k)) xs.
Proof.
  exists (scan (MarkerWorld.out h k) (S (width h k)) qs false).
  intro u. rewrite scanned. split;[intros [bad|yes];[discriminate|exact yes]|now right].
Qed.

(** Ignore the answers to padding questions. In particular, padding the
    empty batch must not turn a leap at [] into a positive decision. *)
Theorem room h k qs n : length qs <= n -> exists a : machine n, forall u,
  run a u = true <-> exists xs, In xs qs /\ leap u (MarkerWorld.out h k) (S (width h k)) xs.
Proof.
  intro bound. induction bound as [|n le [a ok]].
  - exact (cut h k qs).
  - exists (query [] (fun _ => a)). exact ok.
Qed.

Print Assumptions fixed.
Print Assumptions scanned.
Print Assumptions cut.
Print Assumptions room.
