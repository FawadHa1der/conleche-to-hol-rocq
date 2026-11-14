(** Exact indexed source key_end from the physical optimized byte scan,
    with only input length below the actual machine word width. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontSourceSkip AguaLFrontSourceNumEnd AguaLFrontHasEscapeSlice
 AguaLFrontKeyEndCode AguaLFrontKeyEndExecution AguaLFrontSourceKeyScan ScanCursor ScanCursorKey.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSkipCode AguaLFrontSourceSkip AguaLFrontSourceNumEnd AguaLFrontHasEscapeSlice
 AguaLFrontKeyEndCode AguaLFrontKeyEndExecution AguaLFrontSourceKeyScan.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyEnd.
Local Opaque U W B UB word byte len8.
Lemma key_value_finish m index : keyEndValue m index=
 let ending:=skipValue m keyClasses index in
 if U ending<?U(len8 m 243) then
 if UB(getD(B 0)(bytes m 243)(U ending))=?34 then ending else W 0 else W 0.
Proof.
 unfold keyEndValue,skipValue.
 destruct(U(len8 m 243)<=?U index)eqn:Outside;
 destruct(U index<?U(len8 m 243))eqn:Inside;try rewrite Inside;try reflexivity;
 apply Z.leb_le in Outside||apply Z.leb_gt in Outside;
 apply Z.ltb_lt in Inside||apply Z.ltb_ge in Inside;lia.
Qed.
Lemma natural_ltb x y : (Z.of_nat x<?Z.of_nat y)=Nat.ltb x y.
Proof.
 destruct(Z.of_nat x<?Z.of_nat y)eqn:Z,(Nat.ltb x y)eqn:N;try reflexivity;
 apply Z.ltb_lt in Z||apply Z.ltb_ge in Z;apply Nat.ltb_lt in N||apply Nat.ltb_ge in N;lia.
Qed.
Theorem key_end_source m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 keyEndValue m index=W(Z.of_nat(ScanCursorKey.keyEnd(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;rewrite key_value_finish;unfold keyClasses;rewrite skip_source by exact Size.
 set(input:=frontInput m);set(start:=Z.to_nat(U index));set(ending:=ScanCursor.skip keyBodyByte input start).
 assert(Length:List.length input=List.length(bytes m 243))by(unfold input,frontInput;apply length_map).
 assert(Index:Z.of_nat start=U index)by(unfold start;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 destruct(ScanCursor.skip_bounds keyBodyByte input start)as[Low High];fold ending in Low,High.
 assert(Bound:0<=Z.of_nat ending<wordModulus).
 { pose proof(U_range index);destruct(Nat.max_spec start(List.length input))as[[Order Max]|[Order Max]];rewrite Max in High;lia. }
 rewrite(word_constant_value(Z.of_nat ending)Bound),input_length_word by exact Size.
 rewrite <-Length,natural_ltb.
 assert(Byte:UB(getD(B 0)(bytes m 243)(Z.of_nat ending))=Z.of_nat(ScanCursor.byteAt input ending)).
 { unfold ScanCursor.byteAt,input;symmetry;apply front_input_nth. }
 rewrite Byte;change 34 with(Z.of_nat 34)at 1;rewrite natural_eqb.
 rewrite key_end_scan;fold ending;cbn zeta.
 destruct(Nat.ltb ending(List.length input)),(Nat.eqb(ScanCursor.byteAt input ending)34);reflexivity.
Qed.
Theorem key_end_source_invoke p fuel name s index values final :lookup p name=Some exactKeyEnd ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorKey.keyEnd(frontInput(heap s))(Z.to_nat(U index))))] /\ final=s.
Proof.
 intros Lookup Size Run;destruct(key_end_invoke p fuel name s index values final Lookup Run)as[Values Final].
 rewrite key_end_source in Values by exact Size;auto.
Qed.
Print Assumptions key_end_source_invoke.
End AguaLFrontSourceKeyEnd.
