(** Caller restoration and complete protocol result of the original intern call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllInternSemantic AguaLArenaAnonAllInternInvoke AguaLArenaLevelStores AguaLArenaAnonCallLevels.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllInternSemantic AguaLArenaAnonAllInternInvoke AguaLArenaLevelStores AguaLArenaAnonCallLevels.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonNameLevels.
Theorem anon_name_level_intern levels graph p fuel name findName pushName growth s values final :
  LevelStores levels (heap s) -> NameStores graph (heap s) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ LevelStores levels (heap final) /\ exists value,values=[value] /\ AnonStoresPost graph value (heap final).
Proof.
  intros Levels Names Find Push Lookup Run.
  pose proof (proj1 (proj2 Names)) as Store.
  destruct (anon_call_levels_preserved levels p fuel name findName pushName growth s _ _ _ values final
    Levels Store Find Push Lookup Run) as [_ Levels'].
  destruct (anon_all_intern_invoke graph p fuel name findName pushName growth s values final Names Find Push Lookup Run)
    as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions anon_name_level_intern.
End AguaLArenaAnonNameLevels.
