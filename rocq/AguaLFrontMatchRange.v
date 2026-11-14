(** The actual literal loop's total result is a finite byte-range comparison.
    All address arithmetic is still modular at this layer; no input or ROM
    layout premises are hidden in the range model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontByteIn
 AguaLFrontMatchCode AguaLFrontMatchTotal.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontByteIn
 AguaLFrontMatchCode AguaLFrontMatchTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchRange.
Definition matchBoolWord (matched:bool):=if matched then W 1 else W 0.
Fixpoint matchRange remaining m table inputAt tableAt :bool:=match remaining with
 |O=>true
 |Datatypes.S remaining=>
  eqb(frontByteAt m(len8 m 243)inputAt)(W(UB(getD(B 0)table(U tableAt)))) &&
  matchRange remaining m table(add inputAt(W 1))(add tableAt(W 1))end.
Local Opaque word byte U W B UB add eqb.
Lemma match_fuel_range remaining m table index offset count cursor :
 U count=U cursor+Z.of_nat remaining ->
 matchFuel(Datatypes.S remaining)m table index offset count cursor=
 Some(matchBoolWord(matchRange remaining m table(add index cursor)(add offset cursor))).
Proof.
 revert cursor;induction remaining as[|remaining IH];intros cursor Count.
 - cbn[matchFuel matchRange matchBoolWord];assert(End:(U cursor<?U count)=false)by(apply Z.ltb_ge;lia).
   rewrite End;reflexivity.
 - assert(Inside:U cursor<U count)by lia.
   assert(Test:(U cursor<?U count)=true)by(apply Z.ltb_lt;exact Inside).
   cbn[matchFuel];rewrite Test;cbn[matchRange];unfold matchEqual,matchByte,matchRom.
   destruct(eqb(frontByteAt m(len8 m 243)(add index cursor))(W(UB(getD(B 0)table(U(add offset cursor))))));
   cbn[andb matchBoolWord];[|reflexivity].
   change(matchFuel(Datatypes.S remaining)m table index offset count(add cursor(W 1))=
    Some(matchBoolWord(matchRange remaining m table(add(add index cursor)(W 1))(add(add offset cursor)(W 1))))).
   rewrite IH by(rewrite(match_cursor_next cursor count Inside);lia).
   rewrite !add_assoc;reflexivity.
Qed.
Theorem match_value_range remaining m table index offset count cursor :
 U count=U cursor+Z.of_nat remaining ->
 matchValue m table index offset count cursor=
 matchBoolWord(matchRange remaining m table(add index cursor)(add offset cursor)).
Proof. intro Count;symmetry;eapply match_fuel_value;apply match_fuel_range;exact Count. Qed.
End AguaLFrontMatchRange.
Print Assumptions AguaLFrontMatchRange.match_value_range.
