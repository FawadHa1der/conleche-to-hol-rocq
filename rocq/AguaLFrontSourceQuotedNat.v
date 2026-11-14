(** Actual quoted-number validation has the exact direct source endpoint.
    Numeric payload conversion is deliberately the separate caller step. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSourceNumEnd AguaLFrontSourceSkip AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNatGuard
 AguaLFrontSkipCode AguaLFrontSourceSubEnd Scan ScanCursor ScanCursorQuotedNat.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontSourceNumEnd AguaLFrontSourceSkip AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNatGuard
 AguaLFrontSkipCode AguaLFrontSourceSubEnd.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceQuotedNat.
Local Opaque word byte U W B UB skipValue.
Theorem quoted_nat_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 quotedNatValue m index=W(Z.of_nat(readerEnd(ScanCursorQuotedNat.scanQuotedNat(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold quotedNatValue;rewrite quote_at_source by exact Size.
 set(b:=frontInput m);set(i:=Z.to_nat(U index)).
 assert(Length:List.length b=List.length(bytes m 243))by(unfold b,frontInput;apply length_map).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 unfold ScanCursorQuotedNat.scanQuotedNat.
 destruct(Nat.eqb(ScanCursor.byteAt b i)34)eqn:Quote;cbn[negb];[|reflexivity].
 apply Nat.eqb_eq in Quote;pose proof(ScanCursorQuotedNat.quote_inside b i Quote)as Inside.
 assert(Step:U(add index(W 1))=Z.of_nat(i+1)).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by(pose proof(U_range index);rewrite <-Index;lia);lia. }
 unfold decimalClasses;rewrite skip_source by exact Size;change decimalByte with Scan.isDigit.
 rewrite Step,Nat2Z.id.
 set(e:=ScanCursor.skipDigits b(i+1)).
 change(ScanCursor.skip Scan.isDigit b(i+1))with e.
 destruct(ScanCursor.skip_bounds Scan.isDigit b(i+1))as[Low High].
 change(i+1<=e)%nat in Low;change(e<=Nat.max(i+1)(List.length b))%nat in High.
 assert(Ending:0<=Z.of_nat e<wordModulus).
 { rewrite Nat.max_r in High by lia;lia. }
 fold b i;fold ScanCursor.skipDigits;fold e.
 unfold eqb;rewrite(word_constant_value(Z.of_nat e)Ending),Step,natural_eqb.
 rewrite quote_at_source by exact Size;rewrite(word_constant_value(Z.of_nat e)Ending),Nat2Z.id;fold b e.
 destruct(Nat.eqb e(i+1)),(Nat.eqb(ScanCursor.byteAt b e)34);cbn[negb orb readerEnd];try reflexivity.
 unfold add;rewrite(word_constant_value(Z.of_nat e)Ending);change(U(W 1))with 1.
 rewrite Nat2Z.inj_add;reflexivity.
Qed.
End AguaLFrontSourceQuotedNat.
Print Assumptions AguaLFrontSourceQuotedNat.quoted_nat_source.
