(** Constructed full next_member invocation, including final input exhaustion.
    Real callee execution and classifier bounds are discharged internally. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberQuote AguaLFrontMemberTotal AguaLFrontMemberResult AguaLFrontMemberLoopComplete.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberQuote AguaLFrontMemberTotal AguaLFrontMemberResult AguaLFrontMemberLoopComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberInvocationComplete.
Local Opaque word byte U W B UB add sub eqb.
Theorem next_member_exists p fuel name keyName valueName skipName classifyName s index want:
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)-Z.to_nat(U index)+2<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index;want]s=Ok(values,final).
Proof.
 intros Lookup Key Value Skip Classify Ready Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(member_loop_complete p(Datatypes.S fuel)keyName valueName skipName classifyName
  (State(heap s)(localsInit[index;want]))Key Value Skip Classify Ready Size Enough)as[q[t Loop]].
 unfold invoke;rewrite Lookup.
 change(exists values final,bind(step p(exec p fuel)(Seq(memberLoop keyName valueName classifyName)memberFail)
   (State(heap s)(localsInit[index;want])))
   (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 cbn[step];change(step p(exec p fuel)(memberLoop keyName valueName classifyName)
  (State(heap s)(localsInit[index;want]))=Ok(q,t))in Loop.
 rewrite Loop;destruct q;cbn[bind retVal];try(rewrite member_fail;cbn[bind retVal]);eauto.
Qed.
Theorem next_member_complete p fuel name keyName valueName skipName classifyName s index want:
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)-Z.to_nat(U index)+2<fuel)%nat ->
 invoke p(exec p fuel)name[index;want]s=Ok(nextMemberValue(heap s)index want,s).
Proof.
 intros Lookup Key Value Skip Classify Ready Size Enough.
 destruct(next_member_exists p fuel name keyName valueName skipName classifyName s index want
  Lookup Key Value Skip Classify Ready Size Enough)as[values[final Run]].
 destruct(next_member_result p fuel name keyName valueName skipName classifyName s index want values final
  Lookup Key Value Skip Classify Ready Size Run)as[Values Final];subst;exact Run.
Qed.
Theorem next_member_finite p name keyName valueName skipName classifyName s index want:
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p(3+List.length(bytes(heap s)243))%nat)name[index;want]s=
 Ok(nextMemberValue(heap s)index want,s).
Proof.
 intros Lookup Key Value Skip Classify Ready Size.
 apply next_member_complete with(keyName:=keyName)(valueName:=valueName)(skipName:=skipName)(classifyName:=classifyName);
 try assumption;lia.
Qed.
End AguaLFrontMemberInvocationComplete.
Print Assumptions AguaLFrontMemberInvocationComplete.next_member_finite.
