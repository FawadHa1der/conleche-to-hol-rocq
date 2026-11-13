(** Caller restoration and complete protocol result of the original intern call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllInternSemantic.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllInternSemantic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonAllInternInvoke.
Local Opaque U W.
Theorem anon_all_intern_invoke graph p fuel name findName pushName growth s values final :
  NameStores graph (heap s) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\ AnonStoresPost graph value (heap final).
Proof.
  intros All FindLookup PushLookup Lookup Run; apply invoke_body with
    (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap s) (localsInit []))=Ok (r,last)) in Body.
  destruct (anon_all_intern_body graph p fuel findName pushName growth
    (State (heap s) (localsInit [])) (nameScratchOpen graph) r last
    All eq_refl FindLookup PushLookup Body) as [value [Signal Result]].
  subst r final; cbn [retVal] in Values; split; [reflexivity|exists value; split; assumption].
Qed.
Print Assumptions anon_all_intern_invoke.
End AguaLArenaAnonAllInternInvoke.
