(** Memory-specific invocation interfaces for the already proved member and
    value readers. They are ordinary theorem premises, discharged for the
    emitted functions by their full execution/source correspondence proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberTotal AguaLFrontMemberResult.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberTotal AguaLFrontMemberResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordContracts.
Definition SubMemberContract p name m:=forall fuel s index want values final,heap s=m ->
 invoke p(exec p fuel)name[index;want]s=Ok(values,final) ->
 values=nextMemberValue m index want /\ final=s.
Definition SubValueContract p name m(value:word->word->word->word):=
 forall fuel s position key start values final,heap s=m ->
 invoke p(exec p fuel)name[position;key;start]s=Ok(values,final) ->
 values=[value position key start] /\ final=s.
Theorem sub_member_contract p name keyName valueName skipName classifyName m:
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->SubMemberContract p name m.
Proof.
 intros Name Key Value Skip Classify Groups Size fuel s index want values final Heap Run.
 destruct(next_member_result p fuel name keyName valueName skipName classifyName s index want values final
 Name Key Value Skip Classify Groups ltac:(rewrite Heap;exact Size)Run)as[Values Same];rewrite Heap in Values;auto.
Qed.
End AguaLFrontSubRecordContracts.
Print Assumptions AguaLFrontSubRecordContracts.sub_member_contract.
