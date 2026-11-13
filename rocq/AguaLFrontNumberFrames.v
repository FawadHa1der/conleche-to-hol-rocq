(** Actual numeric-name interning preserves both complete ID-table stores,
    through persistent/scratch hits and optional growth on fresh insertion. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameGraph AguaLArenaNameLevelState
  AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInvokeFrame
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameGraph AguaLArenaNameLevelState
  AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInvokeFrame
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumberFrames.
Theorem front_number_tables_frame names levels parent p fuel name findName pushName pb sb state pre num values final :
  NameLevelState names levels (heap state) -> NameDenotes names pre parent ->
  WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok(values,final) ->
  FrontTableFrame 64 (W 70) (MemoSchema 72 (W 64)) (heap state) (heap final) /\
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) (heap state) (heap final).
Proof.
  intros State Parent Bases Find Push Lookup Run.
  destruct (number_invoke_frame names parent p fuel name findName pushName pb sb state pre num
    (nameScratchOpen names) values final (state_names _ _ _ State) Parent Bases eq_refl Find Push Lookup Run)
    as [_ [value [Values Frame]]].
  split;[eapply constructor_name_table_frame|eapply constructor_level_table_frame];exact Frame.
Qed.
Print Assumptions front_number_tables_frame.
End AguaLFrontNumberFrames.
