(** Two publicly checked words differ only in order. Their common
    depth maximum is sufficient for a named continuation but loses
    information when the last call exposes the argument directly. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep.
From Depth Require Import Examples.
From Peel Require Jump Path PathCases Strip.
Import ListNotations.

Definition rising:=[id 1;id 3].
Definition falling:=[id 3;id 1].
Definition evaluate f w:=Jump.evaluate f env [] empty_context w payload.
Definition execute f w:=whnf f env [] empty_context (wrap w payload).

Example checked :
  check_declarations 8 [] batch=Accept env /\
  check 8 env [] empty_context (wrap rising payload) dom=Accept tt /\
  check 8 env [] empty_context (wrap falling payload) dom=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example profiles :
  Path.plan (Path.table env) rising=(2%N,[],5,3,3) /\
  Path.plan (Path.table env) falling=(2%N,[],5,5,1).
Proof. vm_compute. repeat split. Qed.

Example threshold :
  map (fun f=>execute f rising) (seq 0 5)=repeat (Decline OutOfFuel) 5 /\
  map (fun f=>execute f falling) (seq 0 6)=repeat (Decline OutOfFuel) 6 /\
  execute 5 rising=Accept payload /\ execute 6 falling=Accept payload /\
  evaluate 4 rising=Decline OutOfFuel /\ evaluate 5 rising=Accept payload /\
  evaluate 5 falling=Decline OutOfFuel /\ evaluate 6 falling=Accept payload.
Proof. vm_compute. repeat split. Qed.

Definition measure w :=
  let '(d,r,h,_,_):=Path.plan (Path.table env) w in
  (d,r,h,fold_right Nat.add 0 (map (Strip.depth env) w)).

(** Even with fixed table, payload and fuel, the cost, residual,
    maximum and sum together cannot determine success. *)
Theorem insufficient :
  ~exists test:(N*list name*nat*nat)->Prop,forall w,
    check 8 env [] empty_context (wrap w payload) dom=Accept tt ->
    (test (measure w) <-> execute 5 w=Accept payload).
Proof.
  intros (test & spec). destruct checked as (_ & a & b).
  assert (same:measure rising=measure falling) by reflexivity.
  assert (hit:test (measure rising)).
  { apply (spec rising a). exact (proj1 (proj2 (proj2 threshold))). }
  rewrite same in hit. apply (spec falling b) in hit. vm_compute in hit. discriminate.
Qed.

Example return_to_name :
  evaluate 5 (rising++[id 0])=Decline OutOfFuel /\
  evaluate 5 (falling++[id 0])=Decline OutOfFuel /\
  evaluate 6 (rising++[id 0])=Accept answer /\
  evaluate 6 (falling++[id 0])=Accept answer.
Proof. vm_compute. repeat split. Qed.

Example preflight :
  let bad:=ELit (LitNat 0) in
  Jump.evaluate 0 env [] empty_context rising bad=Decline OutOfFuel /\
  Jump.evaluate 1 env [] empty_context rising bad=Decline UnsupportedExpression /\
  Jump.evaluate 6 env [] empty_context [id 0] bad=Decline UnsupportedExpression /\
  Jump.skip NormalReduction env [] empty_context 1 5 [id 0] bad=Accept (call (id 0) bad).
Proof. vm_compute. repeat split. Qed.

Example callback :
  let run f w:=Jump.evaluate f PathCases.graph' [] empty_context w PathCases.x in
  run 2 [PathCases.hook]=Decline UnsupportedExpression /\
  run 3 PathCases.early=Decline OutOfFuel /\
  run 4 PathCases.early=Decline UnsupportedExpression /\
  run 14 PathCases.query'=Decline OutOfFuel /\
  run 4 [PathCases.cold;PathCases.stop;PathCases.warm;PathCases.hook]=
    Accept (wrap [PathCases.stop;PathCases.warm;PathCases.hook] PathCases.x).
Proof. vm_compute. repeat split. Qed.

Print Assumptions checked.
Print Assumptions profiles.
Print Assumptions threshold.
Print Assumptions insufficient.
Print Assumptions return_to_name.
Print Assumptions preflight.
Print Assumptions callback.
