(** A guarded physical byte test equals the indexed source observation
    when its sought byte differs from the source's zero default. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontByteGuard AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords ScanCursor.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontByteGuard AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceByteGuard.
Local Opaque word byte U W B UB eqb.
Theorem byte_guard_source m index n:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->(0<n)%nat ->Z.of_nat n<wordModulus ->
 byteGuardValue m index(W(Z.of_nat n))=Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))n.
Proof.
 intros Size Nonzero Bound;unfold byteGuardValue;rewrite input_length_word by exact Size.
 set(i:=Z.to_nat(U index));assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite <-Index,<-Length,natural_ltb.
 assert(Byte:W(UB(getD(B 0)(bytes m 243)(Z.of_nat i)))=W(Z.of_nat(ScanCursor.byteAt(frontInput m)i))).
 { f_equal;unfold ScanCursor.byteAt;symmetry;apply front_input_nth. }
 rewrite Byte,natural_words_eq by(try apply natural_byte_bound;exact Bound).
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;cbn[andb];[reflexivity|].
 apply Nat.ltb_ge in Inside;unfold ScanCursor.byteAt;rewrite nth_overflow by exact Inside.
 symmetry;apply Nat.eqb_neq;lia.
Qed.
End AguaLFrontSourceByteGuard.
Print Assumptions AguaLFrontSourceByteGuard.byte_guard_source.
