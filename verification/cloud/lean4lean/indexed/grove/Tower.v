(** Reflexive alpha comparison visits every node of the painted
    binary tree. The fast path has a fixed budget of 256 nodes. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows BottomWorld BottomView.
From Joint Require BottomCompare.
From Weave Require Import Witness.
From Grove Require Import Forest.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint nodes n:=match n with 0=>7 | S k=>S (nodes k+nodes k) end.

Lemma paid n m :
  core_alpha m (paint (level n)) (paint (level n))=
    if nodes n<=?m then (true,m-nodes n) else (false,0).
Proof.
  induction n as [|n ih] in m|-*.
  - destruct m as [|[|[|[|[|[|[|m]]]]]]];try reflexivity. change ((true,m)=(true,m-0)). now rewrite Nat.sub_0_r.
  - destruct m as [|m];[reflexivity|].
    change ((let '(ok,rem):=core_alpha m (paint (level n)) (paint (level n)) in
             if ok then core_alpha rem (paint (level n)) (paint (level n)) else (false,rem))
        =if (nodes n+nodes n)<=?m then (true,m-(nodes n+nodes n)) else (false,0)).
    rewrite ih. destruct (Nat.leb_spec (nodes n) m) as [le|short].
    + rewrite ih. destruct (Nat.leb_spec (nodes n) (m-nodes n)),
        (Nat.leb_spec (nodes n+nodes n) m);try lia;[|reflexivity].
      rewrite Nat.sub_add_distr. reflexivity.
    + now rewrite (proj2 (Nat.leb_gt (nodes n+nodes n) m) ltac:(lia)).
Qed.

Lemma width n : (nodes n<=256 <-> n<=5).
Proof.
  destruct n as [|[|[|[|[|[|k]]]]]];try (split;intros;vm_compute;lia).
  assert (511<=nodes (S (S (S (S (S (S k))))))).
  { induction k as [|k ih];[apply le_n|].
    set (j:=S (S (S (S (S (S k)))))) in *.
    change (511<=S (nodes j+nodes j)). lia. }
  lia.
Qed.

Lemma fast n : core_alpha_eq (paint (level n)) (paint (level n))=(n<=?5).
Proof.
  unfold core_alpha_eq. rewrite paid. pose proof (width n).
  destruct (Nat.leb_spec (nodes n) 256),(Nat.leb_spec n 5);try lia;reflexivity.
Qed.

Theorem bill n : BottomCompare.bill (level n) (level n)=S (n-5).
Proof.
  induction n as [|n ih];[reflexivity|].
  change ((if core_alpha_eq (paint (level (S n))) (paint (level (S n)))
           then 1 else S (if BottomCompare.same (level n) (level n)
             then Nat.max (BottomCompare.bill (level n) (level n)) (BottomCompare.bill (level n) (level n))
             else BottomCompare.bill (level n) (level n)))=S (S n-5)).
  rewrite fast,Nat.max_id,ih. destruct (BottomCompare.same _ _),(Nat.leb_spec (S n) 5);lia.
Qed.

Print Assumptions paid.
Print Assumptions width.
Print Assumptions fast.
Print Assumptions bill.
