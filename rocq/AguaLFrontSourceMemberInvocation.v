(** The actual next_member call supplies precisely the typed prefix consumed
    by the source object parser. This joins the machine invocation theorem to
    the source loop equation; field readers remain the explicit next stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorObject AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontSourceMemberModel AguaLFrontSourceMemberResult
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember.
Import ListNotations X64Words AguaL ScanTypes ScanCursorObject AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontSourceMemberModel AguaLFrontSourceMemberResult
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberInvocation.
Theorem next_member_view p fuel name keyName valueName skipName classifyName s index want values final :
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index;W(Z.of_nat(wantCode want))]s=Ok(values,final) ->
 values=encodeMember(viewWords(memberView(frontInput(heap s))(Z.to_nat(U index))want)) /\ final=s.
Proof.
 intros Lookup Key Value Skip Classify Ready Size Run.
 destruct(next_member_source p fuel name keyName valueName skipName classifyName s index(W(Z.of_nat(wantCode want)))
 values final Lookup Key Value Skip Classify Ready Size Run)as[Values Same].
 replace(Z.to_nat(U(W(Z.of_nat(wantCode want)))))with(wantCode want)in Values by(destruct want;reflexivity).
 rewrite member_words in Values;auto.
Qed.
Theorem next_member_object {State}(fields:Key->option(Slot State))required seen(state:State)
 p fuel name keyName valueName skipName classifyName s index want values final :
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index;W(Z.of_nat(wantCode want))]s=Ok(values,final) ->
 exists view,values=encodeMember(viewWords view) /\
 successOnly(scanLoop fields required(frontInput(heap s))(Z.to_nat(U index))want seen state)=
 finishComplete fields required(frontInput(heap s))seen state view /\ final=s.
Proof.
 intros Lookup Key Value Skip Classify Ready Size Run.
 destruct(next_member_view p fuel name keyName valueName skipName classifyName s index want values final
 Lookup Key Value Skip Classify Ready Size Run)as[Values Same].
 eexists;split;[exact Values|split;[apply object_member|exact Same]].
Qed.
End AguaLFrontSourceMemberInvocation.
Print Assumptions AguaLFrontSourceMemberInvocation.next_member_object.
