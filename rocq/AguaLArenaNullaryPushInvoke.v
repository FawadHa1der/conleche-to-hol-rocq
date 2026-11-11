(** Full actual nullary push call, including caller restoration and memory refinement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema
  AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaNullaryPushCode
  AguaLArenaNullaryPushBody AguaLArenaNullaryPushRoom.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema
  AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaNullaryPushCode
  AguaLArenaNullaryPushBody AguaLArenaNullaryPushRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushInvoke.
Local Opaque U W.
Theorem nullary_push_invoke p name fuel schema growth s tier j values final :
  SchemaWF schema -> recordWidth schema=W 1 ->
  TierLayout schema (heap s) tier -> count schema (heap s) tier=W 0 ->
  lookup p name=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  invoke p (exec p fuel) name [tier;j] s=Ok (values,final) ->
  values=[W 0] /\
  final=State (appendRecord schema (heap s) tier [W 0] j (W 0) (W 0)) (locals s) /\
  PushRoom schema (heap s) tier.
Proof.
  intros WF Width Layout Empty Lookup Run; apply invoke_body with
    (fd:=exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryPushBody (recordArray schema) (slotArray schema) (countAddress schema) growth)
    (State (heap s) (localsInit [tier;j]))=Ok (r,last)) in Body.
  destruct (nullary_push_body p (exec p fuel) schema growth (State (heap s) (localsInit [tier;j])) r last
    WF Width Layout Empty Body) as [Signal Memory].
  pose proof (nullary_push_room p (exec p fuel) schema growth (State (heap s) (localsInit [tier;j])) r last
    Width Empty Body) as Room.
  subst r; cbn [retVal] in Values; split; [exact Values|split; [rewrite Memory in Output; exact Output|exact Room]].
Qed.
Print Assumptions nullary_push_invoke.
End AguaLArenaNullaryPushInvoke.
