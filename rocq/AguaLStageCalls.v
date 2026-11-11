(** Successful execution of actual no-argument stage calls exposes their
    real interpreter runs and the exact caller-local result copying. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLBceLoads.
Import ListNotations AguaL AguaLBceLoads.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLStageCalls.

Definition initialStageCalls tail :=
  Seq (Call [2%nat] "cap_check" []) (Seq (Call [2%nat] "pb_check" []) tail).

Theorem stage_call_then p k slot name tail s r t :
  step p k (Seq (Call [slot] name []) tail) s=Ok (r,t) ->
  exists values u, invoke p k name [] s=Ok (values,u) /\
    step p k tail (setLocs u [slot] values)=Ok (r,t).
Proof.
  cbn [step evalArgs bind]; intro Run.
  destruct (bind_ok Run) as [[signal mid] [Call Tail]].
  destruct (bind_ok Call) as [[values u] [Invoke Result]].
  inversion Result; subst signal mid; exists values,u; auto.
Qed.

Print Assumptions stage_call_then.
End AguaLStageCalls.
