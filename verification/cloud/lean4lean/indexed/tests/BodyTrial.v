(** Finite public admission runs outside the head-only comparison.
    Every body returns a bound variable from under k unused binders.
    The header changes its return type by beta and delta conversion.
    A control interchanges the two constructor indices. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Singleton LimitDecl LimitGate PrefixMatchAlias
  BodyAdmission BodyChecks BodyConvertedChecks BodyConversion.
Import ListNotations.

Fixpoint lambdas k e :=
  match k with 0 => e | S i => ELam NameAnon BDefault prop (lambdas i e) end.
Fixpoint products k e :=
  match k with 0 => e | S i => EPi NameAnon BDefault prop (products i e) end.
Fixpoint wrappers j e := match j with 0 => e | S i => wrap (wrappers i e) end.
Definition alias d := nth d [pbody; p u; q; r] pbody.
Definition domain (ok:bool) := appB (selector u (if ok then 1 else 0)).
Definition term k ok := ELam NameAnon BDefault (domain ok) (lambdas k (EBVar k)).
Definition header d k j ok :=
  EPi NameAnon BDefault (domain ok) (products k (wrappers j (alias d))).
Definition example d k j ok :=
  InputTheorem BodyChecks.fresh [alpha] (header d k j ok) (term k ok).
Definition outcome d k j ok fuel :=
  match admit fuel env (example d k j ok) with
  | Accept _ => 1
  | Reject TypeMismatch => 2
  | Decline OutOfFuel => 0
  | _ => 3
  end.
(** A finite prediction fitted to the threshold observations.
    Zeros encode fuel exhaustion, ones acceptance, twos type mismatch. *)
Definition threshold d k j (ok:bool) :=
  if ok && (d =? 0) && (j =? 0) then Nat.max 2 (S k)
  else k + Nat.max (if ok then Nat.max 4 (2+d) else 7)
                   (j + (if d =? 0 then 4 else 3)).
Definition agrees d k j ok n :=
  let expected := if n <? threshold d k j ok then 0 else if ok then 1 else 2 in
  Nat.eqb (outcome d k j ok n) expected.
Definition cases := flat_map (fun d => flat_map (fun k =>
  flat_map (fun j => [(d,k,j,true);(d,k,j,false)]) (seq 0 10))
  (seq 0 6)) (seq 0 4).
Definition failed := filter (fun '(d,k,j,ok) =>
  negb (forallb (agrees d k j ok) (seq 0 20))) cases.
Eval vm_compute in (length cases, firstn 10 failed).

Definition edges d k j ok :=
  let t := threshold d k j ok in
  forallb (agrees d k j ok) [0;t-1;t;S t;30].
Definition more := flat_map (fun d => flat_map (fun k =>
  flat_map (fun j => [(d,k,j,true);(d,k,j,false)]) (seq 10 5))
  (seq 6 6)) (seq 0 4).
Eval vm_compute in (length more, filter (fun '(d,k,j,ok) => negb (edges d k j ok)) more).

(** One more alias can save fuel. Also test the crossed index at the
    same fuel values. These are specific calls in the fixed history. *)
Example cheaper :
  admit 8 env (example 0 2 3 true) = Decline OutOfFuel /\
  outcome 0 2 3 true 9 = 1 /\
  outcome 1 2 3 true 8 = 1 /\
  outcome 1 2 3 false 8 = 0 /\
  outcome 1 2 3 false 9 = 2.
Proof. vm_compute. repeat split. Qed.
Print Assumptions cheaper.
