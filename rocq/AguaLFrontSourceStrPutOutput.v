(** End-to-end result of actual str_put_esc: the returned physical pool
    slice is exactly source unescaping of the supplied body, the full
    PoolOK invariant is preserved, and all previously live bytes survive.
    Caller parsing/UTF-8 validation and earlier initialization remain separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputSlice AguaLFrontOutputNaturals AguaLFrontPoolReadList
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel AguaLFrontOutputTrace
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution AguaLFrontStrPutBounds
  AguaLFrontStrPutWritten AguaLFrontStrPutPool AguaLFrontStrPutPoolOK AguaLFrontSourceLoopOutput Scan.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputSlice AguaLFrontOutputNaturals AguaLFrontPoolReadList
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel AguaLFrontOutputTrace
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution AguaLFrontStrPutBounds
  AguaLFrontStrPutWritten AguaLFrontStrPutPool AguaLFrontStrPutPoolOK AguaLFrontSourceLoopOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStrPutOutput.
Local Opaque word byte U W add sub escapeCheckedLoop escapeLoopOutput.
Theorem str_put_trace_source p fuel name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape escapeClasses escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  exists emitted,escapeLoopOutput fuel(heap s)escapeClasses(poolTop(heap s))ending start(W 0)=Some emitted /\
    Scan.unescape(frontRemaining(heap s)ending start)=Some(outputNaturals emitted).
Proof.
  intros Lookup Read Write Run.
  destruct(str_put_invoke_bounds p fuel escapeClasses name escapeName utf8Name s start ending values final Lookup Run)as[Order End].
  destruct(str_put_checked_invoke p fuel escapeClasses name escapeName utf8Name s start ending values final Lookup Read Write Run)
    as[Locals Model].
  unfold strPutCheckedModel in Model.
  destruct(escapeCheckedLoop fuel(heap s)escapeClasses(poolTop(heap s))(poolTier(poolTop(heap s)))
    (poolIndex(poolTop(heap s)))ending start(W 0))as[[count after]|]eqn:Loop;[|discriminate].
  exact(source_loop_output _ _ _ _ _ _ _ _ Order Loop).
Qed.
Theorem str_put_source_output p fuel name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape escapeClasses escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap s) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  exists count output,values=[poolTop(heap s);count] /\
    Scan.unescape(frontRemaining(heap s)ending start)=Some output /\
    U count=Z.of_nat(List.length output) /\
    namePoolBytes(heap final)(poolTop(heap s))count=output /\
    PoolOK(heap final) /\ PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)).
Proof.
  intros Lookup Read Write OK Run.
  destruct(str_put_written p fuel escapeClasses name escapeName utf8Name s start ending values final Lookup Read Write OK Run)
    as[count[emitted[Values[Trace[Count Cells]]]]].
  destruct(str_put_trace_source p fuel name escapeName utf8Name s start ending values final Lookup Read Write Run)
    as[other[Other Source]].
  rewrite Trace in Other;injection Other as Same;subst other.
  exists count,(outputNaturals emitted);split;[exact Values|split;[exact Source|split]].
  - unfold outputNaturals;rewrite length_map;exact Count.
  - split;[apply pool_read_list;assumption|split].
    + eapply str_put_pool_ok;eassumption.
    + eapply str_put_pool_prefix;eassumption.
Qed.
Print Assumptions str_put_source_output.
End AguaLFrontSourceStrPutOutput.
