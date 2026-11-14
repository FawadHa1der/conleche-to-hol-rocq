(** The actual zero-depth braced scanner has exactly the source endpoint.
    Sufficient fuel is derived from finite input length, and depth cannot
    wrap because it is bounded by the bytes already consumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontBracedInvocation
 AguaLFrontBracedWordModel AguaLFrontSourceBracedFuel ScanCursor ScanCursorStringEnd ScanCursorBraced.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontBracedInvocation
 AguaLFrontBracedWordModel AguaLFrontSourceBracedFuel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBraced.
Lemma braced_source_fuel_same fuel other b i depth:
 (List.length b-i<=fuel)%nat ->(List.length b-i<=other)%nat ->
 ScanCursorBraced.skipFuel fuel b i depth=ScanCursorBraced.skipFuel other b i depth.
Proof.
 revert other i depth;induction fuel as[|fuel IH];intros other i depth Enough Other.
 - destruct other;[reflexivity|cbn[ScanCursorBraced.skipFuel];rewrite(proj2(Nat.ltb_ge i(List.length b))ltac:(lia));reflexivity].
 - destruct other as[|other].
   + cbn[ScanCursorBraced.skipFuel];rewrite(proj2(Nat.ltb_ge i(List.length b))ltac:(lia));reflexivity.
   + cbn[ScanCursorBraced.skipFuel];destruct(Nat.ltb i(List.length b))eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
     destruct(Nat.eqb(ScanCursor.byteAt b i)34).
     * destruct(Nat.eqb(ScanCursorStringEnd.strClose b(i+1))0);[reflexivity|].
       destruct(Nat.ltb i(ScanCursorStringEnd.strClose b(i+1)+1))eqn:Advance;
       [apply Nat.ltb_lt in Advance;apply IH;lia|reflexivity].
     * destruct(Nat.eqb(ScanCursor.byteAt b i)10);[reflexivity|].
       destruct(Nat.eqb(ScanCursor.byteAt b i)123||Nat.eqb(ScanCursor.byteAt b i)91);[apply IH;lia|].
       destruct(Nat.eqb(ScanCursor.byteAt b i)125||Nat.eqb(ScanCursor.byteAt b i)93);[destruct depth|];try reflexivity;apply IH;lia.
Qed.
Local Opaque word byte U W bracedWordFuel.
Theorem braced_value_source m index depth:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 U depth+Z.of_nat(List.length(bytes m 243)-Z.to_nat(U index))<wordModulus ->
 bracedValue m index depth=
 [W(Z.of_nat(ScanCursorBraced.skipBraced(frontInput m)(Z.to_nat(U index))(Z.to_nat(U depth))))].
Proof.
 intros Size Depth;rewrite braced_value_word.
 set(i:=Z.to_nat(U index));set(d:=Z.to_nat(U depth)).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Level:Z.of_nat d=U depth)by(unfold d;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 replace index with(W(Z.of_nat i))at 1 by(rewrite Index;apply W_U).
 replace depth with(W(Z.of_nat d))at 1 by(rewrite Level;apply W_U).
 rewrite braced_word_source by(try assumption;rewrite Index||rewrite Level;pose proof(U_range index);lia).
 f_equal;f_equal;f_equal;unfold ScanCursorBraced.skipBraced;apply braced_source_fuel_same;
 unfold frontInput;rewrite length_map;lia.
Qed.
Theorem braced_value_source_zero m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 bracedValue m index(W 0)=[W(Z.of_nat(ScanCursorBraced.skipBraced(frontInput m)(Z.to_nat(U index))0))].
Proof. intro Size;apply(braced_value_source m index(W 0));[exact Size|change(0+Z.of_nat(List.length(bytes m 243)-Z.to_nat(U index))<wordModulus);lia]. Qed.
End AguaLFrontSourceBraced.
Print Assumptions AguaLFrontSourceBraced.braced_value_source_zero.
