(** Actual successful execution of both packed read_nat statement branches.
    All real eight-byte load checks remain in the interpreter evaluation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDecimalWord AguaLFrontReadNatCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDecimalWord AguaLFrontReadNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatPacked.
Definition readMask top w:=evalBin BShl(W 1085102592571150095)(evalBin BShl(sub(W top)w)(W 3)).
Definition readOneValue m ending width:=swar8Word(evalBin BAnd(le64(bytes m 243)(U(sub ending(W 8))))(readMask 7 width)).
Definition readTwoValue m ending width:=
 add(mul(swar8Word(evalBin BAnd(le64(bytes m 243)(U(sub ending(W 16))))(readMask 15 width)))(W 100000000))
 (swar8Word(evalBin BAnd(le64(bytes m 243)(U(sub ending(W 8))))(W 1085102592571150095))).
Local Opaque word byte U W add sub mul evalBin le64.
Theorem read_nat_one p k state signal final :
 step p k readNatOne state=Ok(signal,final) ->
 signal=Returned[readOneValue(heap state)(locals state 1)(locals state 3)] /\ heap final=heap state.
Proof.
 intro Run;cbn[readNatOne decimalLoadExpr decimalMaskExpr decimalStage decimalFinish
 step evalE evalArgs bind ld8x8 src8 setLoc locals heap Nat.eqb]in Run.
 unfold ld8x8 in Run;cbn[src8 heap setLoc]in Run.
 change(evalBin BSub(locals state 1)(W 8))with(sub(locals state 1)(W 8))in Run.
 destruct(U(sub(locals state 1)(W 8))+8<=?Z.of_nat(List.length(bytes(heap state)243)))eqn:Read;
 cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Output;subst signal final;split;reflexivity.
Qed.
Theorem read_nat_two p k state signal final :
 step p k readNatTwo state=Ok(signal,final) ->
 signal=Returned[readTwoValue(heap state)(locals state 1)(locals state 3)] /\ heap final=heap state.
Proof.
 intro Run;cbn[readNatTwo decimalLoadExpr decimalMaskExpr decimalStage decimalFinish
 step evalE evalArgs bind ld8x8 src8 setLoc locals heap Nat.eqb]in Run.
 unfold ld8x8 in Run;cbn[src8 heap setLoc]in Run.
 change(evalBin BSub(locals state 1)(W 16))with(sub(locals state 1)(W 16))in Run.
 destruct(U(sub(locals state 1)(W 16))+8<=?Z.of_nat(List.length(bytes(heap state)243)))eqn:First;
 cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 change(evalBin BSub(locals state 1)(W 8))with(sub(locals state 1)(W 8))in Run.
 destruct(U(sub(locals state 1)(W 8))+8<=?Z.of_nat(List.length(bytes(heap state)243)))eqn:Last;
 cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Output;subst signal final;split;reflexivity.
Qed.
Print Assumptions read_nat_one.
Print Assumptions read_nat_two.
End AguaLFrontReadNatPacked.
