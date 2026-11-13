(** Actual nullary intern calls preserve every location outside their constructor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaNullaryInternFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaNullaryInternFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInvokeFrame.
Local Opaque U W.
Theorem nullary_invoke_frame A D kind c (key:A) p fuel name findName pushName growth s on persistent scratch values final :
  (forall a,a=key) -> recordWidth (constructorSchema c)=W 1 ->
  NullaryStore A D kind (constructorSchema c) (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray (constructorSchema c))) ->
  lookup p pushName=Some (exactNullaryPush (recordArray (constructorSchema c)) (slotArray (constructorSchema c)) (countAddress (constructorSchema c)) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\ ConstructorFrame c (heap s) (heap final).
Proof.
  intros Unique Width Rel FindLookup PushLookup Lookup Run; apply invoke_body with
    (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap s) (localsInit []))=Ok (r,last)) in Body.
  destruct (nullary_intern_frame A D kind c key p fuel findName pushName growth
    (State (heap s) (localsInit [])) on persistent scratch r last
    Unique Width Rel FindLookup PushLookup Body) as [value [Signal Result]].
  subst r final; cbn [retVal] in Values; split; [reflexivity|exists value; split; assumption].
Qed.
Print Assumptions nullary_invoke_frame.
End AguaLArenaNullaryInvokeFrame.
