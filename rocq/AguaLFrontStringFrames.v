(** Actual string-name interning preserves both complete ID-table stores,
    through persistent/scratch hits and optional growth on fresh insertion. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameGraph AguaLArenaNameLevelState
  AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringInvokeFrame
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameGraph AguaLArenaNameLevelState
  AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringInvokeFrame
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringFrames.
Theorem front_string_tables_frame names levels parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final :
  NameLevelState names levels (heap state) -> NameDenotes names pre parent ->
  WordBases (constructorSchema CStr) pb sb ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok(values,final) ->
  FrontTableFrame 64 (W 70) (MemoSchema 72 (W 64)) (heap state) (heap final) /\
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) (heap state) (heap final).
Proof.
  intros State Parent Bases Hash Eq Match Find Push Lookup Run.
  destruct (string_invoke_frame names parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l
    values final (state_names _ _ _ State) Parent Bases Hash Eq Match Find Push Lookup Run)
    as [_ [value [Values Frame]]].
  split;[eapply constructor_name_table_frame|eapply constructor_level_table_frame];exact Frame.
Qed.
Print Assumptions front_string_tables_frame.
End AguaLFrontStringFrames.
