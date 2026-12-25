(** Application trees of Church numerals and a single ground operator.
    The type annotation is recovered from the position in the tree. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import Arrows.
From Weave Require Import Witness.
From Chord Require Triple.
Local Unset Lia Cache.

Inductive block:= num (r:nat) | join (l r:block).
Inductive input:= base | push (q:block) (x:input).

Fixpoint level n:=match n with 0=>b | S k=>arr (level k) (level k) end.
Fixpoint compile (n:nat) q:=match q with
  | num r=>Triple.num (level n) r
  | join l r=>Arrows.app (compile (S n) l) (compile n r)
  end.
Fixpoint term x:tm tree:=match x with
  | base=>var 0
  | push q y=>Arrows.app (compile 0 q) (term y)
  end.
Definition top x:=Arrows.app (term x) id.

Fixpoint value q:=match q with num r=>r | join l r=>value r^value l end.
Fixpoint uses x:=match x with base=>1 | push q y=>value q*uses y end.
Fixpoint cost q:=match q with num r=>2*r+4 | join l r=>cost l+cost r end.
Fixpoint size x:=match x with base=>4 | push q y=>cost q+size y end.
Fixpoint good n q:=match q with num r=>n<=r | join l r=>good n l /\ good n r end.
Fixpoint valid n x:=match x with base=>True | push q y=>good n q /\ valid n y end.

Definition winner:=push (join (join (num 2) (num 3)) (num 4)) base.
Lemma triple : top winner=Triple.top 2 3 4.
Proof. reflexivity. Qed.

Print Assumptions triple.
