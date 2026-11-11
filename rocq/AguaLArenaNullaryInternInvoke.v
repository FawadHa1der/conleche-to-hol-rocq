(** Caller restoration and complete protocol result of the original intern call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternOutcome AguaLArenaNullaryInternBody.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternOutcome AguaLArenaNullaryInternBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternInvoke.
Local Opaque U W.
Theorem nullary_intern_invoke A D kind schema (key:A) p fuel name findName pushName growth s on persistent scratch values final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray schema)) ->
  lookup p pushName=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\
    NullaryInternOutcome A D kind schema key dd (heap s) on persistent scratch value (heap final).
Proof.
  intros Unique WF Width Rel FindLookup PushLookup Lookup Run; apply invoke_body with
    (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap s) (localsInit []))=Ok (r,last)) in Body.
  destruct (nullary_intern_body A D kind schema key p fuel findName pushName growth
    (State (heap s) (localsInit [])) on persistent scratch r last dd
    Unique WF Width Rel FindLookup PushLookup Body) as [value [Signal Result]].
  subst r final; cbn [retVal] in Values; split; [reflexivity|exists value; split; assumption].
Qed.
Print Assumptions nullary_intern_invoke.
End AguaLArenaNullaryInternInvoke.
