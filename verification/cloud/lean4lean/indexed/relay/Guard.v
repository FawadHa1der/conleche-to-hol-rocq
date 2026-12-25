(** The guard remains necessary even for fully checked definitions
    and a typed closed query. A hidden lambda adds a second binder
    to the original batch without spending a second unit of fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower.
From Front Require Import HeadStep.
From Live Require Import Twins.
From Beta Require Batch.
From Relay Require Meter.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition arg:=body (ident a).
Definition fn:=body (ident b).
Definition dom:=paint (D b).
Definition cod:=paint b.
Definition type:=paint (arr (D b) b).
Definition under:=ELam NameAnon BDefault cod (EBVar 1).
Definition risky:=EApp (EApp under arg) arg.
Definition guessed:=EMData (core_beta under [arg;arg]).
Definition outer y:=ELam NameAnon BDefault dom y.
Definition context y:=[entry exposed z [] type (outer y)].
Definition install y:=[submit exposed z [] type (outer y)].
Definition query:=call z fn.
Definition run f y:=whnf f (context y) [] empty_context query.

Example checked :
  check_declarations 12 [] (install risky)=Accept (context risky) /\
  check_declarations 12 [] (install guessed)=Accept (context guessed) /\
  check 12 (context risky) [] empty_context query cod=Accept tt /\
  check 12 (context guessed) [] empty_context query cod=Accept tt /\
  check_defeq 12 [] [] empty_context (outer risky) (outer guessed)=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example missed :
  Batch.next risky=None /\
  run 3 risky=Accept arg /\ run 3 guessed=Decline OutOfFuel /\
  run 4 risky=Accept arg /\ run 4 guessed=Accept arg.
Proof. vm_compute. repeat split. Qed.

Theorem all f :
  run f risky=(if 3<=?f then Accept arg else Decline OutOfFuel) /\
  run f guessed=(if 4<=?f then Accept arg else Decline OutOfFuel).
Proof. destruct f as [|[|[|[|f]]]];split;reflexivity. Qed.

Theorem undecided n : Meter.probe n (context risky) [z]=None.
Proof. destruct n;reflexivity. Qed.

Print Assumptions checked.
Print Assumptions missed.
Print Assumptions all.
Print Assumptions undecided.
