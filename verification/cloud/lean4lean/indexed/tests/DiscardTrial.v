From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows ArrowControl TreeCheck TreeCheckCall TreeCheckProgram
 Discard DiscardInfer DiscardCheck DiscardControl DiscardGrid.
Import ListNotations.
Definition i := single base.
Definition j := single (target base).
Definition ok := ap j i.
Definition bad := ap i i.
Definition left := branch true (target base) (target (target base)) ok j.
Definition right := branch false (target base) (target (target base)) ok j.
Definition invalid := branch true (target base) (target base) ok bad.
Definition samples := [i;j;ok;bad;left;right;invalid;ap right left].
Definition same {A} (eq:A -> A -> bool) (x y : result A) :=
  match x,y with
  | Accept a, Accept b => eq a b
  | Reject TypeMismatch, Reject TypeMismatch
  | Decline OutOfFuel, Decline OutOfFuel => true
  | _,_ => false
  end.
Definition trial n t :=
  same expr_eqb (whnf n [] [] empty_context (out t)) (timed (S (steps t)) n (iden (tip t))) &&
  same expr_eqb (infer n [] [] empty_context (out t)) (report n (S (demand t)) (good t) (T (answer t))) &&
  forallb (fun s => same (fun _ _ => true) (check_defeq n [] [] empty_context (out t) (out s))
    (report n (check_cost t s) (agrees t s) tt)) samples.
Example finite : forallb (fun n => forallb (trial n) samples) (seq 0 8) = true.
Proof. vm_compute. reflexivity. Qed.
Example erased : defeq 3 [] [] empty_context (guarded (target base) loop) (iden base) = Accept true /\
   check_defeq 5 [] [] empty_context (guarded (target base) loop) (iden base) = Reject TypeMismatch /\
   whnf 10 [] [] empty_context (guarded (target base) loop) = Decline OutOfFuel.
Proof. vm_compute. repeat split. Qed.
Print Assumptions finite.
Print Assumptions erased.
