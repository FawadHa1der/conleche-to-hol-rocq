(** The member model terminates within one step per input byte and has a
    unique result independent of sufficient fuel. This removes the interpreter
    fuel parameter from every successful actual next_member result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontMemberCode.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontMemberCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberTotal.
Local Opaque word byte U W B UB add sub eqb.
Lemma member_more_progress m index want next want' : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 memberNext m index want=MemberMore next want' ->
 U index<Z.of_nat(List.length(bytes m 243)) /\ U next=U index+1.
Proof.
 intros Size Step;unfold memberNext in Step.
 destruct(U index<?U(len8 m 243))eqn:Inside;try discriminate;apply Z.ltb_lt in Inside.
 unfold len8 in Inside;rewrite word_constant_value in Inside by lia.
 remember(W(UB(getD(B 0)(bytes m 243)(U index))))as c.
 assert(Next:U(add index(W 1))=U index+1).
 { rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia).
   rewrite Z.mod_small;[reflexivity|pose proof(U_range index);lia]. }
 destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13))),
   (eqb c(W 125)),(eqb c(W 44)),(negb(eqb want(W 0))),(eqb c(W 34));
 try discriminate;inversion Step;subst;auto.
Qed.
Lemma member_fuel_more fuel larger m index want values : (fuel<=larger)%nat ->
 memberFuel fuel m index want=Some values -> memberFuel larger m index want=Some values.
Proof.
 revert larger index want;induction fuel as[|fuel IH];intros larger index want Order Result;[discriminate|].
 destruct larger as[|larger];[lia|];cbn [memberFuel] in *.
 destruct(memberNext m index want);[exact Result|eapply IH;[lia|exact Result]].
Qed.
Lemma member_fuel_unique fuel other m index want left right :
 memberFuel fuel m index want=Some left ->memberFuel other m index want=Some right ->left=right.
Proof.
 intros Left Right;destruct(Nat.le_ge_cases fuel other)as[Order|Order].
 - pose proof(member_fuel_more fuel other m index want left Order Left);congruence.
 - pose proof(member_fuel_more other fuel m index want right Order Right);congruence.
Qed.
Theorem member_fuel_complete fuel m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 (List.length(bytes m 243)-Z.to_nat(U index)<fuel)%nat ->exists values,memberFuel fuel m index want=Some values.
Proof.
 intro Size;revert index want;induction fuel as[|fuel IH];intros index want Room;[lia|].
 cbn [memberFuel];destruct(memberNext m index want)as[values|next want']eqn:Step;[eauto|].
 apply IH;destruct(member_more_progress m index want next want' Size Step)as[Inside Next].
 pose proof(U_range index);rewrite Next,Z2Nat.inj_add by lia;cbn [Z.to_nat];lia.
Qed.
Definition nextMemberValue m index want := match memberFuel(Datatypes.S(List.length(bytes m 243)))m index want with
 | Some values=>values | None=>memberError end.
Theorem member_value m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 memberFuel(Datatypes.S(List.length(bytes m 243)))m index want=Some(nextMemberValue m index want).
Proof.
 intro Size;destruct(member_fuel_complete(Datatypes.S(List.length(bytes m 243)))m index want Size ltac:(lia))as[values Run].
 unfold nextMemberValue;rewrite Run;reflexivity.
Qed.
Theorem member_fuel_value fuel m index want values : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 memberFuel fuel m index want=Some values ->values=nextMemberValue m index want.
Proof.
 intros Size Run;eapply member_fuel_unique;[exact Run|apply member_value;exact Size].
Qed.
Print Assumptions member_value.
End AguaLFrontMemberTotal.
