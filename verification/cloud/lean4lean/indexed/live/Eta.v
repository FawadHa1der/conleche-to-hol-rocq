(** A publicly admitted, checked application at the former boundary.
    Retain the exact de Bruijn shift, even for an open argument. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower
  ComposeData PickTable NeutralRead NeutralAdmit MixedCases.
From Joint Require Reduction Scott.
From Front Require Import HeadScan HeadStep HeadDecide.
From Bridge Require CostTable Alarm Fast Release.
From Live Require Suspend Compressed.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition c:=index 102.
Definition fwd:=ELam NameAnon BDefault (paint b) (call z (EBVar 0)).
Definition new:=submit exposed c [] (paint (D b)) fwd.
Definition batch:=MixedCases.start++[proposal;fresh;new].
Definition env:=entry exposed c [] (paint (D b)) fwd::completed.
Definition y:=ELam NameAnon BDefault (paint (D (leaf 0))) (EApp (EBVar 1) (EBVar 0)).
Definition output t:=ELam NameAnon BDefault (paint (D (leaf 0))) (EApp (Syntax.lift 1 0 t) (EBVar 0)).

Example admitted :
  check_declarations 6 [] batch=Accept env /\
  check 6 env [] g (call c x) (paint b)=Accept tt /\
  check 6 env [] g (call z x) (paint b)=Accept tt /\
  check 6 env [] g (output x) (paint b)=Accept tt /\
  Fast.run env [c]=None /\ Fast.run env [z]=None /\ Suspend.peek env z=Some y.
Proof. vm_compute. repeat split. Qed.

Theorem eta mode fuel ps ctx w ds tail t :
  decide env w=Some (ds,z::tail) -> safe t ->
  whnf_method (checker_mode mode fuel env ps) ctx (wrap w t)=
    if (S (length ds)<?whnf_round_limit mode) && (HeadExact.price ds<=?fuel)
    then Accept (output (wrap tail t)) else Decline OutOfFuel.
Proof.
  intros hit guard. rewrite (@Suspend.method mode env ps ctx w ds z tail y t fuel hit
    ltac:(reflexivity) guard). reflexivity.
Qed.

Lemma small mode : 2<whnf_round_limit mode.
Proof. destruct mode;apply Nat.ltb_lt;reflexivity. Qed.

Definition probe t:=body (label (fun _:unit=>leaf 0) t).

Theorem both mode ps ctx t fuel :
  let run n:=whnf_method (checker_mode mode fuel env ps) ctx (call n (probe t)) in
  run z=(if 2<=?fuel then Accept (output (probe t)) else Decline OutOfFuel) /\
  run c=(if 3<=?fuel then Accept (output (probe t)) else Decline OutOfFuel).
Proof.
  assert (guard:safe (probe t)) by (intros n;destruct t;reflexivity).
  pose proof (small mode) as size.
  split.
  - pose proof (@eta mode fuel ps ctx [z] [] [] _ eq_refl guard) as h.
    cbn [length] in h. rewrite (proj2 (Nat.ltb_lt 1 (whnf_round_limit mode)) (Nat.lt_trans _ _ _ (Nat.lt_succ_diag_r 1) size)) in h. exact h.
  - pose proof (@eta mode fuel ps ctx [c] [c] [] _ eq_refl guard) as h.
    cbn [length] in h. rewrite (proj2 (Nat.ltb_lt _ _) size) in h. exact h.
Qed.

Example probes mode :
  whnf_method (checker_mode mode 2 env []) g (call z (probe Reduction.identity))=
    Accept (output (probe Reduction.identity)) /\
  whnf_method (checker_mode mode 2 env []) g (call c (probe Reduction.omega))=
    Decline OutOfFuel /\
  whnf_method (checker_mode mode 3 env []) g (call c (probe Reduction.omega))=
    Accept (output (probe Reduction.omega)) /\ ~WeakHead.wh_halts Reduction.omega.
Proof.
  split;[exact (proj1 (both mode [] g Reduction.identity 2))|].
  split;[exact (proj2 (both mode [] g Reduction.omega 2))|].
  split;[exact (proj2 (both mode [] g Reduction.omega 3))|exact Scott.omega_never].
Qed.

Example open_argument :
  whnf 3 env [] g (call c x)=Accept y /\
  whnf 3 env [] g (call c x)<>Accept
    (ELam NameAnon BDefault (paint (D (leaf 0))) (EApp x x)).
Proof. vm_compute. split;[reflexivity|discriminate]. Qed.

Print Assumptions admitted.
Print Assumptions eta.
Print Assumptions small.
Print Assumptions both.
Print Assumptions probes.
Print Assumptions open_argument.
