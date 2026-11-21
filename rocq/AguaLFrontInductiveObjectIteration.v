(** Original object iteration derives the actual source-key view and field
    invocation directly from next_member and the concrete lexical functions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberInvocation
 AguaLFrontDeclMemberNatural AguaLFrontInductiveMemberReframe AguaLFrontInductiveObjectCode
 AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectStepModel.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberInvocation
 AguaLFrontDeclMemberNatural AguaLFrontInductiveMemberReframe AguaLFrontInductiveObjectCode
 AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectStepModel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectIteration.
Local Opaque U W eqb invoke exec add.
Theorem ind_object_iteration p fuel s want signal final:
 IndObjectLexicalLookups p->locals s 3=W(Z.of_nat(wantCode want))->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 step p(exec p fuel)indObjectIteration s=Ok(signal,final)->
 IndObjectStepResult p fuel s(memberView(frontInput(heap s))(Z.to_nat(U(locals s 0)))want)signal final.
Proof.
 intros[Next Key Value Skip Classify Groups]Want Size Run.
 cbn[indObjectIteration step evalE evalArgs bind]in Run;rewrite Want in Run.
 destruct(invoke p(exec p fuel)"next_member"[locals s 0;W(Z.of_nat(wantCode want))]s)
 as[[members after]|error]eqn:NextCall;cbn[bind]in Run;[|discriminate].
 destruct(next_member_view p fuel "next_member" "key_end" "value_at" "skip_ws" "key_at" s(locals s 0)want members after
 Next Key Value Skip Classify Groups Size NextCall)as[Members Same];subst members after.
 destruct(memberView(frontInput(heap s))(Z.to_nat(U(locals s 0)))want)as[|position trailing|position key start];
 cbn[IndObjectStepResult];cbn[encodeMember viewWords map]in Run;unfold indObjectTail in Run.
 - do 3 normalize_constants Run;discriminate.
 - do 4 normalize_constants Run;injection Run as Signal Final;subst signal final;split;reflexivity.
 - do 5 normalize_constants Run.
   match type of Run with context[invoke ?program ?interpreter "ind_member" ?args ?ready]=>
   change(invoke program interpreter "ind_member"args ready)with
   (invoke program interpreter "ind_member"args(State(heap s)(locals ready)))in Run;
   rewrite(member_invoke_reframe program interpreter "ind_member"args s(locals ready))in Run end.
   destruct(invoke p(exec p fuel)"ind_member"[locals s 1;locals s 2;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s)
   as[[values after]|error]eqn:Field;normalize_constants Run;[|discriminate].
   destruct(U(hd(W 0)values)<=?U(W(Z.of_nat position)))eqn:Progress;normalize_constants Run;[discriminate|].
   apply Z.leb_gt in Progress;injection Run as Signal Final;subst signal final.
   split;[reflexivity|exists values,after;split;[reflexivity|split;[exact Progress|reflexivity]]].
Qed.
End AguaLFrontInductiveObjectIteration.
Print Assumptions AguaLFrontInductiveObjectIteration.ind_object_iteration.
