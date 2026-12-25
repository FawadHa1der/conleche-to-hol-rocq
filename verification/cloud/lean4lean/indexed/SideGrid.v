(** Check the two packing inequalities on six orderings of three
    coordinates and on either choice of an absent outside variable.
    The four-coordinate case with both outside variables lit has
    a direct symbolic proof. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SidePack SideWeight SideFamily.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition absent m r t := [[m;0;r;t];[m;r;0;t]].
Definition perm a b c :=
  absent a b c ++ absent a c b ++ absent b a c ++
  absent b c a ++ absent c a b ++ absent c b a.
Definition digits := seq 0 8.
Definition rows := flat_map (fun i=>flat_map (fun j=>flat_map
  (fun k=>perm i (i+j) (i+j+k)) digits) digits) digits.
Definition ok x := (nth 0 x 0=?0) ||
  ((nth 1 x 0=?0) && (nth 2 x 0=?0) && (Nat.max 6 (nth 0 x 0+2)<?nth 3 x 0)).
Definition cuts b x := length (filter (separates x) (pairs b)).
Definition lost b x := losses (base b) x (pairs b).
Definition test x := (cuts false x<=?1) && (cuts true x<=?1) &&
  (if ok x then lost true x+lost false x<=?2 else true).

Lemma computed : forallb test rows=true.
Proof. vm_compute. reflexivity. Qed.

Theorem read x : In x rows ->
  (forall b,cuts b x<=1) /\ (ok x=true -> lost true x+lost false x<=2).
Proof.
  intro mem. pose proof (proj1 (forallb_forall _ _) computed x mem) as t.
  unfold test in t. rewrite !andb_true_iff,!Nat.leb_le in t.
  split;[intros [];tauto|intro e;rewrite e in t;now apply Nat.leb_le].
Qed.

Print Assumptions computed.
Print Assumptions read.
