(** A successful quoted-numeric endpoint encloses at least one digit and
    both quotes. These source bounds justify the caller's physical read_nat
    interval without strengthening accepted numeric payloads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNat AguaLFrontSourceSubEnd
 Scan ScanCursor ScanCursorResult ScanCursorQuotedNat.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNat AguaLFrontSourceSubEnd ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceQuotedNatBounds.
Lemma quoted_source_bounds b i value ending:ScanCursorQuotedNat.scanQuotedNat b i=Success value ending ->
 (i+3<=ending<=List.length b)%nat.
Proof.
 unfold ScanCursorQuotedNat.scanQuotedNat;destruct(negb(Nat.eqb(ScanCursor.byteAt b i)34));[discriminate|].
 destruct(Nat.eqb(ScanCursor.skipDigits b(i+1))(i+1)||negb(Nat.eqb(ScanCursor.byteAt b(ScanCursor.skipDigits b(i+1)))34))eqn:Stop;
 [discriminate|].
 intro Run;inversion Run;subst value ending.
 apply orb_false_iff in Stop as[Nonempty Quote];apply Nat.eqb_neq in Nonempty;apply negb_false_iff,Nat.eqb_eq in Quote.
 pose proof(ScanCursorQuotedNat.quote_inside _ _ Quote).
 pose proof(proj1(ScanCursor.skip_bounds Scan.isDigit b(i+1)))as Low;
 change(i+1<=ScanCursor.skipDigits b(i+1))%nat in Low;lia.
Qed.
Local Opaque word byte U W quotedNatValue.
Theorem quoted_value_bounds m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->quotedNatValue m index<>W 0 ->
 U index+3<=U(quotedNatValue m index) /\ U(quotedNatValue m index)<=Z.of_nat(List.length(bytes m 243)).
Proof.
 intros Size Nonzero;rewrite quoted_nat_source in Nonzero|-* by exact Size.
 destruct(ScanCursorQuotedNat.scanQuotedNat(frontInput m)(Z.to_nat(U index)))as[value ending|tag position]eqn:Run;
 cbn[readerEnd]in Nonzero|-*;[|contradiction].
 destruct(quoted_source_bounds _ _ _ _ Run)as[First Last].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite word_constant_value by lia;pose proof(U_range index);rewrite <- (Z2Nat.id(U index))at 1 by lia;lia.
Qed.
End AguaLFrontSourceQuotedNatBounds.
Print Assumptions AguaLFrontSourceQuotedNatBounds.quoted_value_bounds.
