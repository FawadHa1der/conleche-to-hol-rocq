(** Full original string-name interning calls restore every caller local
    and return a recursively denoting name in a physically observed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringAllInternComplete AguaLArenaStringAllInternInvoke AguaLArenaStringCallLevels AguaLArenaLevelStores.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringAllInternComplete AguaLArenaStringAllInternInvoke AguaLArenaStringCallLevels AguaLArenaLevelStores.
Unset Implicit Arguments.
Module AguaLArenaStringNameLevels.
Local Opaque U W.
Theorem string_name_level_intern levels graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final :
  LevelStores levels (heap state) -> NameStores graph (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CStr) pb sb ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ LevelStores levels (heap final) /\ exists value,values=[value] /\ StringStoresPost graph parent (namePoolBytes (heap state) o l) value (heap final).
Proof.
  intros Levels Names Parent Bases Hash Eq Match Find Push Lookup Run.
  destruct (string_call_levels levels graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final
    Levels Names Parent Bases Hash Eq Match Find Push Lookup Run) as [_ [v [Values Levels']]].
  destruct (string_all_intern_invoke graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final
    Names Parent Bases Hash Eq Match Find Push Lookup Run) as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions string_name_level_intern.
End AguaLArenaStringNameLevels.
