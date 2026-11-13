(** Each exact name-intern function preserves the initialized shared
    state and all previously successful finite level evaluations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandle AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllInternSemantic AguaLArenaAnonAllInternInvoke AguaLArenaLevelStores AguaLArenaAnonCallLevels AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberAllInternSemantic AguaLArenaNumberAllInternInvoke AguaLArenaNumberCallLevels AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringAllInternComplete AguaLArenaStringAllInternInvoke AguaLArenaStringCallLevels AguaLArenaNameLevelState AguaLArenaAnonNameLevels AguaLArenaNumberNameLevels AguaLArenaStringNameLevels.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandle AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaAnonAllInternSemantic AguaLArenaAnonAllInternInvoke AguaLArenaLevelStores AguaLArenaAnonCallLevels AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberAllInternSemantic AguaLArenaNumberAllInternInvoke AguaLArenaNumberCallLevels AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringAllInternComplete AguaLArenaStringAllInternInvoke AguaLArenaStringCallLevels AguaLArenaNameLevelState AguaLArenaAnonNameLevels AguaLArenaNumberNameLevels AguaLArenaStringNameLevels.
Unset Implicit Arguments.
Module AguaLArenaNameLevelCalls.
Theorem anon_shared_state levels graph p fuel name findName pushName growth s values final :
  NameLevelState graph levels (heap s) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\ NameLevelStep graph levels (AguaLArenaNameDenotation.NameAnon) value (heap s) (heap final).
Proof.
  intros State Find Push Lookup Run; destruct State as [Names Levels Built].
  destruct (anon_name_level_intern levels graph p fuel name findName pushName growth s values final
    Levels Names Find Push Lookup Run) as [Locals [Levels' [value [Values Post]]]].
  split; [exact Locals|]; exists value; split; [exact Values|].
  eapply (name_level_state_post graph levels _ value (heap s) (heap final)); [constructor;assumption|exact Levels'|exact Post].
Qed.
Print Assumptions anon_shared_state.
Theorem number_shared_state levels graph parent p fuel name findName pushName pb sb state pre num values final :
  NameLevelState graph levels (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ NameLevelStep graph levels (AguaLArenaNameDenotation.NameNum parent (Z.to_nat (U num))) value (heap state) (heap final).
Proof.
  intros State Parent Bases Find Push Lookup Run; destruct State as [Names Levels Built].
  destruct (number_name_level_intern levels graph parent p fuel name findName pushName pb sb state pre num values final
    Levels Names Parent Bases Find Push Lookup Run) as [Locals [Levels' [value [Values Post]]]].
  split; [exact Locals|]; exists value; split; [exact Values|].
  eapply (name_level_state_post graph levels _ value (heap state) (heap final)); [constructor;assumption|exact Levels'|exact Post].
Qed.
Print Assumptions number_shared_state.
Theorem string_shared_state levels graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final :
  NameLevelState graph levels (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CStr) pb sb ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ NameLevelStep graph levels (AguaLArenaNameDenotation.NameStr parent (namePoolBytes (heap state) o l)) value (heap state) (heap final).
Proof.
  intros State Parent Bases Hash Eq Match Find Push Lookup Run; destruct State as [Names Levels Built].
  destruct (string_name_level_intern levels graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final
    Levels Names Parent Bases Hash Eq Match Find Push Lookup Run) as [Locals [Levels' [value [Values Post]]]].
  split; [exact Locals|]; exists value; split; [exact Values|].
  eapply (name_level_state_post graph levels _ value (heap state) (heap final)); [constructor;assumption|exact Levels'|exact Post].
Qed.
Print Assumptions string_shared_state.
End AguaLArenaNameLevelCalls.
