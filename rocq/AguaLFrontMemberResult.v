(** Complete successful next_member execution returns the unique bounded-input
    scanner result, independently of the amount of interpreter fuel supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberExecution AguaLFrontMemberTotal.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberExecution AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberResult.
Theorem next_member_result p fuel name keyName valueName skipName classifyName s index want values final :
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index;want]s=Ok(values,final) ->
 values=nextMemberValue(heap s)index want /\ final=s.
Proof.
 intros Lookup Key Value Skip Classify Ready Size Run.
 destruct(next_member_invoke p fuel name keyName valueName skipName classifyName s index want values final
 Lookup Key Value Skip Classify Ready Run)as[Result Same].
 split;[apply(member_fuel_value fuel(heap s)index want values Size Result)|exact Same].
Qed.
Print Assumptions next_member_result.
End AguaLFrontMemberResult.
