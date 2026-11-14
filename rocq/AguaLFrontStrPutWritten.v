(** The actual complete string writer's returned slice contains exactly
    the concatenated trace of its real copy and UTF-8 operations.  Initial
    PoolOK and successful runtime checks supply all physical capacity facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame
  AguaLFrontPoolRoom AguaLFrontPoolWritten AguaLFrontPoolAppendFrame AguaLFrontCheckedRoom
  AguaLFrontLoopWritten AguaLFrontOutputTrace AguaLFrontStringLoopFrame AguaLFrontStrPutPool
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame
  AguaLFrontPoolRoom AguaLFrontPoolWritten AguaLFrontPoolAppendFrame AguaLFrontCheckedRoom
  AguaLFrontLoopWritten AguaLFrontOutputTrace AguaLFrontStringLoopFrame AguaLFrontStrPutPool
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutWritten.
Local Opaque word byte U W add sub escapeCheckedLoop escapeLoopOutput.
Theorem str_put_written p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap s) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  exists count emitted,values=[poolTop(heap s);count] /\
    escapeLoopOutput fuel(heap s)classes(poolTop(heap s))ending start(W 0)=Some emitted /\
    U count=Z.of_nat(List.length emitted) /\
    (forall n,(n<List.length emitted)%nat ->
      poolRead(heap final)(add(poolTop(heap s))(W(Z.of_nat n)))=nth n emitted(W 0)).
Proof.
  intros Lookup Read Write OK Run.
  destruct(str_put_checked_invoke p fuel classes name escapeName utf8Name s start ending values final Lookup Read Write Run)
    as[Locals Model].
  unfold strPutCheckedModel in Model.
  destruct(escapeCheckedLoop fuel(heap s)classes(poolTop(heap s))(poolTier(poolTop(heap s)))
    (poolIndex(poolTop(heap s)))ending start(W 0))as[[count after]|]eqn:Loop;[|discriminate].
  injection Model as Values Memory.
  pose proof(pool_ok_top _ OK)as Top;pose proof(pool_ok_small _ OK)as Small;pose proof(pool_room_initial _ OK)as Room.
  destruct(escape_loop_written fuel(heap s)classes(poolTop(heap s))ending start(W 0)[]count after
    Top Small Room eq_refl(pool_written_nil _ _)Loop)as[emitted[Output[Count Written]]].
  cbn[app]in Count,Written.
  destruct(escape_checked_loop_room fuel(heap s)classes(poolTop(heap s))ending start(W 0)count after Top Small Room Loop)
    as[NextRoom Prefix].
  pose proof(escape_checked_loop_forget _ _ _ _ _ _ _ _ _ _ _ Loop)as Plain.
  pose proof(escape_loop_growth _ _ _ _ _ _ _ _ _ _ Plain)as Frame.
  pose proof(pool_room_small after(poolTop(heap s))count(pool_small_growth _ _ _ Frame Small)NextRoom)as Capacity.
  exists count,emitted;split;[symmetry;exact Values|split;[exact Output|split;[exact Count|]]].
  intros n Inside;rewrite <-Memory,pool_read_control;apply pool_written_read;[rewrite <-Count;exact Capacity|exact Written|exact Inside].
Qed.
Print Assumptions str_put_written.
End AguaLFrontStrPutWritten.
