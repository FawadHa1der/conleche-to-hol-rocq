(** Exact source loop unrolling for data-statement bodies. Each successful
    iteration consumes one recursive fuel unit; body evaluation is fuel
    independent. This is source semantics, not a machine instruction. *)
From ConLeche Require Import AguaL AguaLBoundsOnly AguaLDataStatements AguaLDataSourceFuel.
Import AguaLBoundsOnly AguaLDataStatements AguaLDataSourceFuel.
Set Implicit Arguments.
Module AguaLDataWhileSource.
Theorem data_while_unroll p n condition body l : DataStatement body ->
  AguaL.exec p (Datatypes.S n) (AguaL.While condition body) l=
  AguaL.bind (AguaL.evalC condition l) (fun value=>if value then
    AguaL.bind (AguaL.step p (AguaL.exec p 0) body l) (fun result=>AguaL.exec p n (AguaL.While condition body) (snd result))
    else AguaL.Ok (AguaL.Normal,l)).
Proof.
  intro Data; cbn [AguaL.exec AguaL.step]; fold (AguaL.exec p 0).
  destruct (AguaL.evalC condition l) as [[]|err]; cbn [AguaL.bind]; try reflexivity.
  rewrite (@data_step_fuel body Data p n 0 l).
  pose proof (@data_statement_signal p 0 body Data l) as Signal.
  destruct (AguaL.step p (AguaL.exec p 0) body l) as [[signal mid]|err]; cbn [AguaL.bind]; [subst signal|]; reflexivity.
Qed.
Definition LoopOutcome (r:AguaL.result (AguaL.signal*AguaL.state)) := match r with
  | AguaL.Ok (signal,_)=>signal=AguaL.Normal
  | AguaL.Error err=>err=AguaL.OutOfBounds \/ err=AguaL.OutOfFuel end.
Theorem data_while_outcome p fuel condition body : DataStatement body -> forall l,
  LoopOutcome (AguaL.exec p fuel (AguaL.While condition body) l).
Proof.
  intro Data; induction fuel as [|fuel IH]; intro l; [right; reflexivity|].
  rewrite (@data_while_unroll p fuel condition body l Data).
  destruct (AguaL.evalC condition l) as [[]|err] eqn:Cond; cbn [AguaL.bind].
  - pose proof (@data_statement_signal p 0 body Data l) as Signal.
    destruct (AguaL.step p (AguaL.exec p 0) body l) as [[signal mid]|err]; cbn [AguaL.bind]; [apply IH|left; exact Signal].
  - reflexivity.
  - left; eapply evalC_error_is_bounds; exact Cond.
Qed.
Print Assumptions data_while_unroll.
Print Assumptions data_while_outcome.
End AguaLDataWhileSource.
