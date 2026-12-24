(** A reachable Direct computation and a syntactically present dual call.
    Discarding the dual call by beta does not bypass checked typing. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker.
From Joint Require Import ExecutableIota DualOpen LimitDecl LimitGate DualChecks BodyChecks RunHeadGate NestedReflect.
Import ListNotations.

Definition g := loc type.
Definition sample i := term type true i.
Definition drop i := EApp (ELam NameAnon BDefault (out type true true) active) (sample i).

Example outside : ~ only ds.
Proof.
  intro h. destruct (h nameF small eq_refl) as [bad|bad];[exact bad|discriminate].
Qed.

Example ignored i f :
  whnf f ds [alpha] g (drop i) =
    if 5 <=? f then Accept point else Decline OutOfFuel.
Proof. destruct f as [|[|[|[|[|k]]]]]; reflexivity. Qed.

Example controls :
  check_defeq 24 ds [alpha] g (drop true) point = Accept tt /\
  check_defeq 24 ds [alpha] g (drop false) point = Reject TypeMismatch /\
  whnf 3 ds [alpha] g (sample false) = Accept (reduct true) /\
  check_defeq 24 ds [alpha] g (sample true) (reduct true) = Accept tt /\
  check_defeq 24 ds [alpha] g (sample false) (reduct true) = Reject TypeMismatch.
Proof. repeat split; reflexivity. Qed.

Print Assumptions outside.
Print Assumptions ignored.
Print Assumptions controls.
