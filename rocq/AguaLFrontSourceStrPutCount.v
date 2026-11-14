(** Complete actual string writing cannot emit more bytes than the input
    interval.  The input interval and helper contracts are execution facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontEscapeLoopCode
  AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel AguaLFrontStrPutCheckedModel
  AguaLFrontStrPutCheckedExecution AguaLFrontStrPutBounds AguaLFrontSourceLoopBounds.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontEscapeLoopCode
  AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel AguaLFrontStrPutCheckedModel
  AguaLFrontStrPutCheckedExecution AguaLFrontStrPutBounds AguaLFrontSourceLoopBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStrPutCount.
Local Opaque word byte U W add escapeCheckedLoop.
Theorem str_put_output_count p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  exists count,values=[poolTop(heap s);count] /\ U count<=U ending-U start.
Proof.
  intros Lookup Read Write Run.
  destruct(str_put_invoke_bounds p fuel classes name escapeName utf8Name s start ending values final Lookup Run)
    as[Order End].
  destruct(str_put_checked_invoke p fuel classes name escapeName utf8Name s start ending values final Lookup Read Write Run)
    as[Locals Model].
  unfold strPutCheckedModel in Model.
  destruct(escapeCheckedLoop fuel(heap s)classes(poolTop(heap s))(poolTier(poolTop(heap s)))
    (poolIndex(poolTop(heap s)))ending start(W 0))as[[count after]|]eqn:Loop;[|discriminate].
  injection Model as Values Memory;exists count;split;[symmetry;exact Values|].
  pose proof(escape_checked_loop_count fuel(heap s)classes(poolTop(heap s))(poolTier(poolTop(heap s)))
    (poolIndex(poolTop(heap s)))ending start(W 0)count after Order End Loop)as Bound.
  change(U(W 0))with 0 in Bound;exact Bound.
Qed.
Print Assumptions str_put_output_count.
End AguaLFrontSourceStrPutCount.
