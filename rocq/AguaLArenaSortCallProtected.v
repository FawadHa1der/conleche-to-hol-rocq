(** Full sort interning restores the caller with a proved footprint because its actual allocation/growth has the proved footprint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaSortInternCode AguaLArenaLevelColumnPushInvoke AguaLArenaSortInternProtected AguaLArenaExtraConstructorFrame
  .
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaSortInternCode AguaLArenaLevelColumnPushInvoke AguaLArenaSortInternProtected AguaLArenaExtraConstructorFrame
  .
Unset Implicit Arguments.
Module AguaLArenaSortCallProtected.
Theorem sort_call_protected p fuel table name findName pushName pb sb state key on persistent scratch values final :
  WordStore word ExprKind (constructorSchema CSort) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 17 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSort)59 table) ->
  lookup p name=Some (exactSortIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ ExtraConstructorFrame CSort 59 (heap state) (heap final).
Proof.
  intros Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactSortIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (sortInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (sort_intern_protected p fuel table findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last Store Find Push Body) as [value [Signal Frame]].
  subst final; exact (conj eq_refl Frame).
Qed.
Print Assumptions sort_call_protected.
End AguaLArenaSortCallProtected.
