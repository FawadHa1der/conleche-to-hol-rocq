(** The literal matcher terminates after at most count-cursor comparisons.
    Cursor increment cannot wrap while cursor<count, for any word count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontMatchCode AguaLFrontMatchExecution.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontMatchCode AguaLFrontMatchExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchTotal.
Local Opaque word byte U W B UB add eqb.
Lemma match_cursor_next cursor count :U cursor<U count ->U(add cursor(W 1))=U cursor+1.
Proof.
 intro Inside;rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia).
 rewrite Z.mod_small;[reflexivity|pose proof(U_range cursor);pose proof(U_range count);lia].
Qed.
Lemma match_fuel_more fuel larger m table index offset count cursor value : (fuel<=larger)%nat ->
 matchFuel fuel m table index offset count cursor=Some value ->
 matchFuel larger m table index offset count cursor=Some value.
Proof.
 revert larger cursor;induction fuel as[|fuel IH];intros larger cursor Order Run;[discriminate|].
 destruct larger as[|larger];[lia|];cbn[matchFuel]in *.
 destruct(U cursor<?U count);[|exact Run].
 destruct(matchEqual m table index offset cursor);[eapply IH;[lia|exact Run]|exact Run].
Qed.
Lemma match_fuel_unique fuel other m table index offset count cursor first second :
 matchFuel fuel m table index offset count cursor=Some first ->
 matchFuel other m table index offset count cursor=Some second ->first=second.
Proof.
 intros First Second;destruct(Nat.le_ge_cases fuel other)as[Order|Order].
 - pose proof(match_fuel_more _ _ _ _ _ _ _ _ _ Order First);congruence.
 - pose proof(match_fuel_more _ _ _ _ _ _ _ _ _ Order Second);congruence.
Qed.
Theorem match_fuel_complete fuel m table index offset count cursor :
 (Z.to_nat(U count)-Z.to_nat(U cursor)<fuel)%nat ->
 exists value,matchFuel fuel m table index offset count cursor=Some value.
Proof.
 revert cursor;induction fuel as[|fuel IH];intros cursor Enough;[lia|].
 cbn[matchFuel];destruct(U cursor<?U count)eqn:Inside;[apply Z.ltb_lt in Inside|eauto].
 destruct(matchEqual m table index offset cursor);[|eauto].
 apply IH;rewrite(match_cursor_next cursor count Inside).
 rewrite Z2Nat.inj_add by(pose proof(U_range cursor);lia);cbn[Z.to_nat].
 pose proof(U_range cursor);pose proof(U_range count);lia.
Qed.
Definition matchValue m table index offset count cursor:=
 match matchFuel(Datatypes.S(Z.to_nat(U count)))m table index offset count cursor with
 |Some value=>value|None=>W 0 end.
Lemma match_value m table index offset count cursor :
 matchFuel(Datatypes.S(Z.to_nat(U count)))m table index offset count cursor=
 Some(matchValue m table index offset count cursor).
Proof.
 destruct(match_fuel_complete(Datatypes.S(Z.to_nat(U count)))m table index offset count cursor ltac:(lia))as[value Run].
 unfold matchValue;rewrite Run;reflexivity.
Qed.
Theorem match_fuel_value fuel m table index offset count cursor value :
 matchFuel fuel m table index offset count cursor=Some value ->value=matchValue m table index offset count cursor.
Proof. intro Run;eapply match_fuel_unique;[exact Run|apply match_value]. Qed.
Theorem match_result p fuel name table s index offset count values final :
 lookup p name=Some(exactMatch table) ->
 invoke p(exec p fuel)name[index;offset;count]s=Ok(values,final) ->
 values=[matchValue(heap s)table index offset count(W 0)] /\ final=s.
Proof.
 intros Lookup Run;destruct(match_invoke p fuel name table s index offset count values final Lookup Run)
 as[value[Values[Model Same]]];apply match_fuel_value in Model;subst;auto.
Qed.
End AguaLFrontMatchTotal.
Print Assumptions AguaLFrontMatchTotal.match_result.
