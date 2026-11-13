(** Full parameter interning restores the caller and preserves all physical
    name stores, because its actual allocation/growth has the proved footprint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaParamInternProtected AguaLArenaProtectedObservations
  AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaParamInternProtected AguaLArenaProtectedObservations
  AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaParamCallProtected.
Theorem param_call_protected p fuel name findName pushName pb sb state key on persistent scratch values final :
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ ConstructorFrame CParam (heap state) (heap final).
Proof.
  intros Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (param_intern_protected p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last Store Find Push Body) as [value [Signal Frame]].
  subst final; exact (conj eq_refl Frame).
Qed.
Theorem param_call_names graph p fuel name findName pushName pb sb state key on persistent scratch values final :
  NameStores graph (heap state) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  NameStores graph (heap final) /\
    forall nf h,denoteMemoryName (heap final) nf h=denoteMemoryName (heap state) nf h.
Proof.
  intros Names Store Find Push Lookup Run.
  pose proof (proj2 (param_call_protected p fuel name findName pushName pb sb state key on persistent scratch values final
    Store Find Push Lookup Run)) as Frame.
  assert (After:NameStores graph (heap final)).
  { apply name_stores_protected with (c:=CParam) (m:=heap state); try discriminate; assumption. }
  split; [exact After|]; intros nf h.
  rewrite (name_memory_readback graph (heap state) (proj1 Names)),
    (name_memory_readback graph (heap final) (proj1 After)); reflexivity.
Qed.
Print Assumptions param_call_names.
End AguaLArenaParamCallProtected.
