(** A non-error result from the actual member scanner retains a physical
    key/closing position at or after its input cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontMemberCode AguaLFrontMemberTotal.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontMemberCode AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberPosition.
Definition MemberLocated m start values:=hd(W 0)values<>W 0->
 U start<=U(hd(W 0)(tl values))<Z.of_nat(List.length(bytes m 243)).
Local Opaque word byte U W B UB add eqb.
Lemma member_error_located m start:MemberLocated m start memberError.
Proof. intro Different;exfalso;apply Different;reflexivity. Qed.
Lemma member_quote_located m start want:U start<Z.of_nat(List.length(bytes m 243))->
 MemberLocated m start(memberQuoteValue m start want).
Proof.
 intro Inside;unfold memberQuoteValue.
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 try apply member_error_located;unfold MemberLocated;cbn[hd tl];intros;lia.
Qed.
Lemma member_done_located m start want values:memberNext m start want=MemberDone values->MemberLocated m start values.
Proof.
 unfold memberNext;destruct(U start<?U(len8 m 243))eqn:Inside.
 - apply Z.ltb_lt in Inside;pose proof(len8_no_larger m 243)as Length.
   remember(W(UB(getD(B 0)(bytes m 243)(U start))))as c.
   destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)));[discriminate|].
   destruct(eqb c(W 125));[intro Done;inversion Done;unfold MemberLocated;cbn[hd tl];intros;lia|].
   destruct(eqb c(W 44)).
   + destruct(negb(eqb want(W 0)));intro Done;[inversion Done;apply member_error_located|discriminate].
   + destruct(eqb c(W 34));intro Done;inversion Done;
     [apply member_quote_located;lia|apply member_error_located].
 - intro Done;inversion Done;apply member_error_located.
Qed.
Lemma member_fuel_located fuel m start want values:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 memberFuel fuel m start want=Some values->MemberLocated m start values.
Proof.
 intro Size;revert start want;induction fuel as[|fuel IH];intros start want Run;[discriminate|].
 cbn[memberFuel]in Run;destruct(memberNext m start want)as[answer|next want']eqn:Step.
 - inversion Run;subst;apply(member_done_located m start want values Step).
 - pose proof(member_more_progress m start want next want' Size Step)as[Inside Next].
   pose proof(IH next want' Run)as Bound;unfold MemberLocated in *;intro Good;specialize(Bound Good);lia.
Qed.
Theorem member_value_located m start want:
 Z.of_nat(List.length(bytes m 243))<wordModulus->MemberLocated m start(nextMemberValue m start want).
Proof.
 intro Size;eapply member_fuel_located;[exact Size|apply member_value;exact Size].
Qed.
End AguaLFrontMemberPosition.
Print Assumptions AguaLFrontMemberPosition.member_value_located.
