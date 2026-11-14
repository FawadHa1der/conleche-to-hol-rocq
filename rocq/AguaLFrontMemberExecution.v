(** The entire actual next_member while loop and function refine the finite
    executable member model. Fuel exhaustion remains distinct from all five
    returned words; every successful function call restores the caller state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontReadOnlyExpr
 AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontMemberQuote AguaLFrontMemberIteration.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontReadOnlyExpr
 AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontMemberQuote AguaLFrontMemberIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberExecution.
Local Opaque word byte U W B UB add sub eqb.
Theorem member_loop_success p fuel keyName valueName skipName classifyName s q t :
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 exec p fuel(memberLoop keyName valueName classifyName)s=Ok(q,t) ->
 memberFuel fuel(heap s)(locals s 0%nat)(locals s 1%nat)=Some(memberReturn q) /\ heap t=heap s /\ q<>Broke.
Proof.
 intros Key Value Skip Classify Ready;revert s q t;induction fuel as[|fuel IH];intros s q t Run;
 [discriminate|].
 change(step p(exec p fuel)(memberLoop keyName valueName classifyName)s=Ok(q,t))in Run.
 unfold memberLoop in Run;cbn [step evalC evalE evalCmp bind] in Run.
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn [bind] in Run.
 - destruct(step p(exec p fuel)(memberBody keyName valueName classifyName)s)as[[r u]|err]eqn:Body;
   cbn [bind] in Run;try discriminate.
   destruct(member_body_success p fuel keyName valueName skipName classifyName s r u
     Key Value Skip Classify Ready Inside Body)as[Heap Post].
   cbn [memberFuel];destruct(memberNext(heap s)(locals s 0%nat)(locals s 1%nat))as[values|index want]eqn:Next.
   + cbn in Post;subst r;inversion Run;subst;repeat split;auto;discriminate.
   + destruct Post as[Normal [Index Want]];subst r.
     change(exec p fuel(memberLoop keyName valueName classifyName)u=Ok(q,t))in Run.
     destruct(IH u q t Run)as[Result [Final Kind]];rewrite Heap,Index,Want in Result.
     repeat split;auto;congruence.
 - inversion Run;subst;cbn [memberFuel];split.
   + unfold memberNext;rewrite Inside;reflexivity.
   + split;[reflexivity|discriminate].
Qed.
Theorem next_member_invoke p fuel name keyName valueName skipName classifyName s index want values final :
 lookup p name=Some(exactNextMember keyName valueName classifyName) ->lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 invoke p(exec p fuel)name[index;want]s=Ok(values,final) ->
 memberFuel fuel(heap s)index want=Some values /\ final=s.
Proof.
 intros Lookup Key Value Skip Classify Ready Run;unfold invoke in Run;rewrite Lookup in Run.
 destruct fuel as[|fuel];[discriminate|].
 change(bind(step p(exec p fuel)(Seq(memberLoop keyName valueName classifyName)memberFail)
   (State(heap s)(localsInit[index;want])))
   (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 cbn [step] in Run.
 destruct(step p(exec p fuel)(memberLoop keyName valueName classifyName)
   (State(heap s)(localsInit[index;want])))as[[q t]|err]eqn:Loop;cbn [bind] in Run;try discriminate.
 pose proof(member_loop_success p(Datatypes.S fuel)keyName valueName skipName classifyName
   (State(heap s)(localsInit[index;want]))q t Key Value Skip Classify Ready Loop)as[Result [Heap Kind]].
 cbn [heap locals localsInit nth] in Result,Heap.
 destruct q.
 - rewrite member_fail in Run;cbn [bind retVal] in Run;cbn [memberReturn] in Result.
   inversion Run;subst;split;[exact Result|rewrite Heap;destruct s;reflexivity].
 - contradiction.
 - cbn [bind retVal] in Run;cbn [memberReturn] in Result.
   inversion Run;subst;split;[exact Result|rewrite Heap;destruct s;reflexivity].
Qed.
Print Assumptions next_member_invoke.
End AguaLFrontMemberExecution.
