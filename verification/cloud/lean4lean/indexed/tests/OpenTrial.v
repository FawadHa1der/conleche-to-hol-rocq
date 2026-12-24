(** Finite VM experiment on the public API. No proof terms or search
    results are imported into the general correspondence. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Universes.
From Joint Require Import LimitGate DualOpen CrossBase.
Import ListNotations.

Fixpoint levels (ps:list name) fuel n :=
  match fuel with 0 => [] | S f =>
  match n with
  | 0 => []
  | 1 => LZero :: map LParam ps
  | S m => map LSucc (levels ps f m) ++
      flat_map (fun p =>
        flat_map (fun a => flat_map (fun b => [LMax a b; LIMax a b])
          (levels ps f (m-p))) (levels ps f p)) (seq 1 (m-1))
  end end.

Definition verdict {A} (r:result A) :=
  match r with
  | Accept _ => 1
  | Reject TypeMismatch => 2
  | Decline OutOfFuel => 0
  | _ => 3
  end.
Definition agrees ps v b i n :=
  let expected := if Bool.eqb b i || Nat.eqb (level_eval (fun _ => 1) v) 0 then 1 else 2 in
  let time := match normalize_level (n-6) v with Accept _ => true | _ => false end in
  let pred := if Bool.eqb b i then 2 <=? n else time in
  let ready := if Bool.eqb b i then 3 <=? n else time in
  Nat.eqb (verdict (call [] ps n v b i)) (if pred then expected else 0) &&
  Nat.eqb (verdict (compare [] ps n v b i)) (if ready then expected else 0).
Definition all_runs ps v :=
  forallb (fun b => forallb (fun i => forallb (agrees ps v b i) (seq 0 14))
    [true;false]) [true;false].
Definition trial ps k :=
  let cases := flat_map (levels ps k) (seq 1 k) in
  (length cases, length (filter (fun v => negb (all_runs ps v)) cases)).
Eval vm_compute in trial [alpha] 6.
Eval vm_compute in trial [beta;alpha] 5.
