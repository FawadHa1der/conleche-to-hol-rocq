(** Full successful execution of the real memo loop follows the finite probe.
    The theorem retains actual bounds checking and source fuel semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindStep.
Import ListNotations X64Words AguaL AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindLoop.
Theorem memo_find_loop p fuel array s r final : exec p fuel (memoFindLoop array) s=Ok (r,final) ->
  heap final=heap s /\ ((r=Normal /\ memoProbeAt array s=[]) \/
    exists values,r=Returned values /\ memoProbeAt array s=values /\ values<>[]).
Proof.
  revert s r final;induction fuel as [|fuel IH];intros s r final Run;[discriminate|].
  change (step p (exec p fuel) (memoFindLoop array) s=Ok(r,final)) in Run.
  unfold memoFindLoop in Run;cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 5)<?U (locals s 2)) eqn:Condition;cbn [bind] in Run.
  - apply Z.ltb_lt in Condition.
    destruct (step p (exec p fuel) (memoFindStep array) s) as [[sig mid]|error] eqn:Body;cbn [bind] in Run;[|discriminate].
    destruct (memo_find_step_model p (exec p fuel) array s sig mid Condition Body) as [Memory [Return|Next]].
    + destruct Return as [values [Signal [Model Nonempty]]];subst sig;injection Run as Signal Output;subst r final.
      split;[exact Memory|right;exists values;auto].
    + destruct Next as [Signal Model];subst sig.
      change (exec p fuel (memoFindLoop array) mid=Ok(r,final)) in Run.
      destruct (IH mid r final Run) as [End Result];split;[rewrite End;exact Memory|].
      destruct Result as [[Signal Done]|[values [Signal [Done Nonempty]]]].
      * left;split;[exact Signal|rewrite Model;exact Done].
      * right;exists values;split;[exact Signal|split;[rewrite Model;exact Done|exact Nonempty]].
  - apply Z.ltb_ge in Condition;injection Run as Signal Output;subst r final.
    split;[reflexivity|left;split;[reflexivity|unfold memoProbeAt;apply memo_probe_full;exact Condition]].
Qed.
Print Assumptions memo_find_loop.
End AguaLArenaMemoFindLoop.
