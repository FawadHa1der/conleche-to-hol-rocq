(** Complete actual str_put_esc execution with every scan and bulk-copy
    range check retained in the resulting memory computation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPool
  AguaLFrontIdGet AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeTail AguaLFrontEscapeIteration
  AguaLFrontEscapeCheckedModel AguaLFrontEscapeCheckedExecution AguaLFrontStrPutCheckedModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPool
  AguaLFrontIdGet AguaLFrontEscapeLoopCode AguaLFrontEscapeCursor AguaLFrontEscapeTail AguaLFrontEscapeIteration
  AguaLFrontEscapeCheckedModel AguaLFrontEscapeCheckedExecution AguaLFrontStrPutCheckedModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutCheckedExecution.
Local Opaque word byte U W add sub escapeLoopCode escapeCheckedLoop.
Theorem str_put_checked_body p fuel classes escapeName utf8Name s signal final :
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> locals s 3=W 0 ->
  step p (exec p fuel) (strPutEscapeBody classes escapeName utf8Name) s=Ok(signal,final) ->
  exists values,signal=Returned values /\
    strPutCheckedModel (Datatypes.S fuel) classes (heap s) (locals s 0) (locals s 1)=Some(values,heap final).
Proof.
  intros Read Write Zero Run;unfold strPutEscapeBody in Run.
  cbn [step evalC evalE evalArgs evalCmp evalBin bind setLoc locals heap Nat.eqb] in Run.
  destruct(U(locals s 1) <? U(locals s 0)) eqn:Order;cbn [bind] in Run;[discriminate|].
  destruct(U(len8 (heap s) 243) <? U(locals s 1)) eqn:Input;cbn [bind] in Run;[discriminate|].
  destruct(ld64 (heap s) (tier0 1) (W 0)) as [top|error] eqn:Top;cbn [bind] in Run;[|discriminate].
  pose proof(front_id_ld64 (heap s) (tier0 1) (W 0) top Top) as TopValue.
  change(poolTop (heap s)=top) in TopValue.
  cbn [step evalC evalE evalArgs evalCmp evalBin bind setLoc locals heap Nat.eqb] in Run.
  change(W(Z.shiftr (U top) (U(W 40) mod 64))) with(poolTier top) in Run.
  change(W(Z.land (U top) (U(W 1099511627775)))) with(poolIndex top) in Run.
  destruct(U(len64 (heap s) (tierA 0 (poolTier top))) <? U(poolIndex top)) eqn:Room;
    cbn [bind] in Run;[discriminate|].
  cbn [step evalE bind setLoc locals heap Nat.eqb] in Run.
  set(ready:=setLoc (setLoc (setLoc (setLoc s 2 top) 9 (poolTier top)) 10 (poolIndex top)) 4 (locals s 0)) in *.
  destruct(step p (exec p fuel) (escapeLoopCode classes escapeName utf8Name) ready)
    as [[r middle]|error] eqn:Loop;cbn [bind] in Run;[|discriminate].
  assert(LoopExec:exec p (Datatypes.S fuel) (escapeLoopCode classes escapeName utf8Name) ready=Ok(r,middle)) by exact Loop.
  destruct(escape_checked_loop_exec p classes escapeName utf8Name Read Write (Datatypes.S fuel) ready r middle LoopExec)
    as [Normal [Model Keep]];subst r;cbn [bind] in Run.
  assert(TopLocal:locals middle 2=top).
  { rewrite(Keep 2%nat ltac:(auto));reflexivity. }
  cbn [step evalE evalArgs evalBin bind] in Run;rewrite TopLocal in Run.
  destruct(bound (W 0) (words (heap middle) (tier0 1))) eqn:Ctl;cbn [bind] in Run;[|discriminate].
  cbn [setHeap heap locals] in Run;rewrite TopLocal in Run.
  injection Run as Signal Output;subst signal final;exists[top;locals middle 3];split;[reflexivity|].
  unfold strPutCheckedModel;rewrite TopValue.
  cbn [ready setLoc locals heap Nat.eqb] in Model;rewrite Zero in Model.
  rewrite Model;reflexivity.
Qed.
Theorem str_put_checked_invoke p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  invoke p (exec p fuel) name [start;ending] s=Ok(values,final) ->
  locals final=locals s /\ strPutCheckedModel fuel classes (heap s) start ending=Some(values,heap final).
Proof.
  intros Lookup Read Write Run;apply invoke_body with(fd:=exactStrPutEscape classes escapeName utf8Name) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) (strPutEscapeBody classes escapeName utf8Name)
    (State(heap s)(localsInit[start;ending]))=Ok(signal,last)) in Body.
  destruct(str_put_checked_body p fuel classes escapeName utf8Name (State(heap s)(localsInit[start;ending]))
    signal last Read Write eq_refl Body) as [result [Signal Model]].
  subst signal final;cbn [retVal] in Values;subst values;split;[reflexivity|exact Model].
Qed.
Print Assumptions str_put_checked_invoke.
End AguaLFrontStrPutCheckedExecution.
