(** Caller restoration and complete protocol result of the original intern call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaZeroInternSemantic.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaZeroInternSemantic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroInternInvoke.
Local Opaque U W.
Theorem zero_intern_invoke N names graph p fuel name findName pushName growth s on values final :
  LevelConstructed graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\ ZeroPost N names graph value (heap final).
Proof.
  intros Built Obs Store FindLookup PushLookup Lookup Run; apply invoke_body with
    (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap s) (localsInit []))=Ok (r,last)) in Body.
  destruct (zero_intern_body N names graph p fuel findName pushName growth
    (State (heap s) (localsInit [])) on r last
    Built Obs Store FindLookup PushLookup Body) as [value [Signal Result]].
  subst r final; cbn [retVal] in Values; split; [reflexivity|exists value; split; assumption].
Qed.
Print Assumptions zero_intern_invoke.
End AguaLArenaZeroInternInvoke.
