(** A physical quote guard is exactly the source byte observation. Beyond
    the physical input the zero default cannot be confused with a quote. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd AguaLFrontQuotedNatCode ScanCursor.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd AguaLFrontQuotedNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceQuotedNatGuard.
Local Opaque word byte U W B UB len8.
Theorem quote_at_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 quoteAt m index=Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))34.
Proof.
 intro Size;unfold quoteAt,eqb;rewrite input_length_word by exact Size.
 rewrite(word_constant_value(UB(getD(B 0)(bytes m 243)(U index))))
 by(pose proof(UB_range(getD(B 0)(bytes m 243)(U index)));unfold wordModulus;lia).
 change(U(W 34))with 34.
 set(i:=Z.to_nat(U index)).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite <-Index,<-Length,natural_ltb,<-front_input_nth.
 change 34 with(Z.of_nat 34)at 1;rewrite natural_eqb.
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;cbn[andb];[reflexivity|].
 apply Nat.ltb_ge in Inside;unfold ScanCursor.byteAt;rewrite nth_overflow by exact Inside;reflexivity.
Qed.
End AguaLFrontSourceQuotedNatGuard.
Print Assumptions AguaLFrontSourceQuotedNatGuard.quote_at_source.
