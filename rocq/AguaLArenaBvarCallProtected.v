(** Full bound-variable interning restores the caller with a proved footprint because its actual allocation/growth has the proved footprint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaBvarInternProtected AguaLArenaProtectedObservations
  .
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaBvarInternProtected AguaLArenaProtectedObservations
  .
Unset Implicit Arguments.
Module AguaLArenaBvarCallProtected.
Theorem bvar_call_protected p fuel name findName pushName pb sb state key on persistent scratch values final :
  WordStore word ExprKind (constructorSchema CBVar) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 23 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CBVar)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ ConstructorFrame CBVar (heap state) (heap final).
Proof.
  intros Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (bvar_intern_protected p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last Store Find Push Body) as [value [Signal Frame]].
  subst final; exact (conj eq_refl Frame).
Qed.
Print Assumptions bvar_call_protected.
End AguaLArenaBvarCallProtected.
