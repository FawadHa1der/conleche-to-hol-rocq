(** Scalar meaning of the actual hexadecimal classifier.  The ordering of the
    two alphabetic branches is immaterial because their ranges are disjoint. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontHexValue.
Import X64Words AguaLArenaHandleBitOps AguaLFrontHexValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexArithmetic.
Definition hexDigitZ c : option Z :=
  if (48 <=? c) && (c <=? 57) then Some(c-48)
  else if (65 <=? c) && (c <=? 70) then Some(c-55)
  else if (97 <=? c) && (c <=? 102) then Some(c-87) else None.
Local Opaque word U W sub.
Lemma subtract_small cp offset : 0<=offset<=U cp ->
  U(sub cp (W offset))=U cp-offset.
Proof.
  intro Bound;rewrite sub_unsigned,word_constant_value by (pose proof(U_range cp);lia).
  apply Z.mod_small;pose proof(U_range cp);lia.
Qed.
Theorem front_hex_nibble_arithmetic cp :
  option_map U(frontHexNibble cp)=hexDigitZ(U cp).
Proof.
  unfold frontHexNibble,hexDigitZ.
  rewrite !word_constant_value by (unfold wordModulus;lia).
  destruct((48 <=? U cp)&&(U cp <=? 57)) eqn:Decimal.
  - apply andb_true_iff in Decimal;destruct Decimal as [Lo Hi];apply Z.leb_le in Lo,Hi.
    cbn [option_map];rewrite subtract_small by lia;reflexivity.
  - destruct((97 <=? U cp)&&(U cp <=? 102)) eqn:Lower;
      destruct((65 <=? U cp)&&(U cp <=? 70)) eqn:Upper;cbn [option_map];try reflexivity.
    + apply andb_true_iff in Lower,Upper;destruct Lower as [L H],Upper as [L' H'];
        apply Z.leb_le in L,H,L',H';lia.
    + apply andb_true_iff in Lower;destruct Lower as [Lo Hi];apply Z.leb_le in Lo,Hi.
      rewrite subtract_small by lia;reflexivity.
    + apply andb_true_iff in Upper;destruct Upper as [Lo Hi];apply Z.leb_le in Lo,Hi.
      rewrite subtract_small by lia;reflexivity.
Qed.
Lemma hex_digit_range c d : hexDigitZ c=Some d -> 0<=d<16.
Proof.
  unfold hexDigitZ;repeat match goal with |- context[if ?x then _ else _]=>destruct x eqn:? end;
    intro H;try discriminate;injection H as H;subst d;
    repeat match goal with H:andb _ _=true |- _ =>apply andb_true_iff in H;destruct H end;
    repeat match goal with H:Z.leb _ _=true |- _=>apply Z.leb_le in H end;lia.
Qed.
Theorem front_hex_nibble_range cp d : frontHexNibble cp=Some d -> U d<16.
Proof.
  intro Digit;pose proof(front_hex_nibble_arithmetic cp) as Scalar;rewrite Digit in Scalar;
    cbn [option_map] in Scalar;apply eq_sym in Scalar;pose proof(hex_digit_range (U cp) (U d) Scalar);lia.
Qed.
Print Assumptions front_hex_nibble_arithmetic.
End AguaLFrontHexArithmetic.
