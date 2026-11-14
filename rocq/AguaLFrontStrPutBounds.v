(** The real string writer's leading guards establish its physical input
    interval without an additional successful-run precondition. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontEscapeLoopCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontEscapeLoopCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutBounds.
Local Opaque word byte U W add sub escapeLoopCode.
Theorem str_put_input_bounds p k classes escapeName utf8Name s signal final :
  step p k (strPutEscapeBody classes escapeName utf8Name)s=Ok(signal,final) ->
  U(locals s 0)<=U(locals s 1) /\
  U(locals s 1)<=Z.of_nat(List.length(bytes(heap s)243)).
Proof.
  intro Run;unfold strPutEscapeBody in Run.
  cbn[step evalC evalE evalCmp bind]in Run.
  destruct(U(locals s 1)<?U(locals s 0))eqn:Order;cbn[bind]in Run;[discriminate|].
  destruct(U(len8(heap s)243)<?U(locals s 1))eqn:Input;cbn[bind]in Run;[discriminate|].
  apply Z.ltb_ge in Order,Input;split;[exact Order|].
  assert(Observed:U(len8(heap s)243)<=Z.of_nat(List.length(bytes(heap s)243))).
  { unfold len8;rewrite U_W;apply Z.mod_le;[lia|unfold wordModulus;lia]. }
  lia.
Qed.
Theorem str_put_invoke_bounds p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  U start<=U ending /\ U ending<=Z.of_nat(List.length(bytes(heap s)243)).
Proof.
  intros Lookup Run;apply invoke_body with(fd:=exactStrPutEscape classes escapeName utf8Name)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
  change(step p(exec p fuel)(strPutEscapeBody classes escapeName utf8Name)
    (State(heap s)(localsInit[start;ending]))=Ok(signal,last))in Body.
  exact(str_put_input_bounds p(exec p fuel)classes escapeName utf8Name _ signal last Body).
Qed.
Print Assumptions str_put_invoke_bounds.
End AguaLFrontStrPutBounds.
