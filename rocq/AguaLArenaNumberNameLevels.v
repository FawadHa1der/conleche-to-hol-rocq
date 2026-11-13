(** Full original numeric-name interning calls restore every caller local
    and return a recursively denoting name in a physically observed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNumberAllInternSemantic AguaLArenaNumberAllInternInvoke AguaLArenaNumberCallLevels AguaLArenaLevelStores.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNumberAllInternSemantic AguaLArenaNumberAllInternInvoke AguaLArenaNumberCallLevels AguaLArenaLevelStores.
Unset Implicit Arguments.
Module AguaLArenaNumberNameLevels.
Theorem number_name_level_intern levels graph parent p fuel name findName pushName pb sb state pre num values final :
  LevelStores levels (heap state) -> NameStores graph (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ LevelStores levels (heap final) /\ exists value,values=[value] /\ NumberStoresPost graph parent num value (heap final).
Proof.
  intros Levels Names Parent Bases Find Push Lookup Run.
  destruct (number_call_levels levels graph parent p fuel name findName pushName pb sb state pre num values final
    Levels Names Parent Bases Find Push Lookup Run) as [_ [v [Values Levels']]].
  destruct (number_all_intern_invoke graph parent p fuel name findName pushName pb sb state pre num values final
    Names Parent Bases Find Push Lookup Run) as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions number_name_level_intern.
End AguaLArenaNumberNameLevels.
