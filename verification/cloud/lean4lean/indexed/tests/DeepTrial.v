(** Re-examine the public admission fuel prediction at larger depths,
    via the proved replacement for the proposition test. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Singleton LimitGate BodyChecks BodyConvertedChecks ZeroFuel.
Require Import BodyTrial.
Import ListNotations.

Definition fast d k j ok n :=
  match quick_admit n env (example d k j ok) with
  | Accept _ => 1
  | Reject TypeMismatch => 2
  | Decline OutOfFuel => 0
  | _ => 3
  end.
Lemma same d k j ok n : outcome d k j ok n = fast d k j ok n.
Proof. unfold outcome,fast. now rewrite same_admit. Qed.

Definition boundary d k j ok :=
  let t := threshold d k j ok in
  (fast d k j ok (t-1) =? 0) && (fast d k j ok t =? if ok then 1 else 2).

Definition deep := flat_map (fun d => flat_map (fun k =>
  flat_map (fun j => [(d,k,j,true);(d,k,j,false)]) [0;1;3])
  [10;30;60;85;90;110;120;125;128;140]) (seq 0 4).

Eval vm_compute in
  (length deep, filter (fun '(d,k,j,ok) => negb (boundary d k j ok)) deep).

Example depth_140 :
  outcome 0 140 0 true 140 = 0 /\ outcome 0 140 0 true 141 = 1 /\
  outcome 0 140 3 true 146 = 0 /\ outcome 1 140 3 true 146 = 1 /\
  outcome 1 140 3 false 147 = 2.
Proof. rewrite !same. vm_compute. repeat split. Qed.
Print Assumptions same.
Print Assumptions depth_140.
