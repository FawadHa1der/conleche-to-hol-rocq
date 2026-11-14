(** Actual successful next_member calls return the natural source object-prefix
    observations: tag, position, comma state, classified key code and value start.
    The record-specific field, duplicate and required-field loop follows later. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontInputList AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode AguaLFrontMemberResult
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontInputList AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode AguaLFrontMemberResult
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberResult.
Theorem next_member_source p fuel name keyName valueName skipName classifyName s index want values final :
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index;want]s=Ok(values,final) ->
 values=encodeMember(sourceMemberValue(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U want))) /\ final=s.
Proof.
 intros Lookup Key Value Skip Classify Ready Size Run.
 destruct(next_member_result p fuel name keyName valueName skipName classifyName s index want values final
 Lookup Key Value Skip Classify Ready Size Run)as[Values Same].
 rewrite(member_value_source(heap s)index want Size)in Values;auto.
Qed.
Print Assumptions next_member_source.
End AguaLFrontSourceMemberResult.
