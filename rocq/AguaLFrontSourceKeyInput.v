(** The exact physical key bytes agree with source indexing on the declared
    key interval. Only reached offsets require bounds; the key's closing quote
    supplies all such bounds, including the first-byte load. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback
 AguaLFrontInputList AguaLFrontKeyWords AguaLFrontKeyDispatchCode
 AguaLFrontKeyGroups AguaLFrontKeyOracle AguaLFrontKeyLocality AguaLFrontSourceKeyDispatch ScanCursor ScanFastKey.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback
 AguaLFrontInputList AguaLFrontKeyWords AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontKeyOracle AguaLFrontKeyLocality AguaLFrontSourceKeyDispatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyInput.
Local Opaque word byte U W B UB add eqb.
Lemma byte_natural m index : Z.to_nat(U(W(UB(getD(B 0)(bytes m 243)(U index)))))=
 ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)).
Proof.
 rewrite word_natural_constant by (pose proof(UB_range(getD(B 0)(bytes m 243)(U index)));unfold wordModulus;lia).
 pose proof(front_input_nth m(Z.to_nat(U index)))as Byte.
 rewrite Z2Nat.id in Byte by apply(U_range index).
 rewrite <-Byte,Nat2Z.id;reflexivity.
Qed.
Lemma add_natural index n : U index+Z.of_nat n<wordModulus ->
 Z.to_nat(U(add index(W(Z.of_nat n))))=(Z.to_nat(U index)+n)%nat.
Proof.
 intro Bound;assert(Index:index=W(U index)).
 { apply U_injective;rewrite U_W,Z.mod_small by apply(U_range index);reflexivity. }
 rewrite Index,add_word_constants,word_constant_value by (pose proof(U_range index);lia).
 rewrite word_constant_value by apply(U_range index).
 rewrite Z2Nat.inj_add by (pose proof(U_range index);lia);rewrite Nat2Z.id;reflexivity.
Qed.
Lemma key_read_inside m index count k :
 (Z.to_nat(U index)+1+Z.to_nat(U count)<List.length(frontInput m))%nat ->
 Z.of_nat(List.length(frontInput m))<wordModulus -> (k+1<Z.to_nat(U count))%nat ->
 keyRead m index k=ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)+1+1+k).
Proof.
 intros Interval Size Reached;unfold keyRead;rewrite byte_natural,add_natural.
 - f_equal;lia.
 - pose proof(U_range index);rewrite Nat2Z.inj_add;lia.
Qed.
Lemma key_first_inside m index count :
 (Z.to_nat(U index)+1+Z.to_nat(U count)<List.length(frontInput m))%nat ->
 Z.of_nat(List.length(frontInput m))<wordModulus ->
 Z.to_nat(U(keyFirst m index))=ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)+1).
Proof.
 intros Interval Size;unfold keyFirst;rewrite byte_natural.
 change 1 with(Z.of_nat 1);rewrite add_natural;[reflexivity|pose proof(U_range index);lia].
Qed.
Theorem key_at_source groups m index count : groups=frontKeyGroups ->
 (Z.to_nat(U index)+1+Z.to_nat(U count)<List.length(frontInput m))%nat ->
 Z.of_nat(List.length(frontInput m))<wordModulus ->
 keyAtValue groups m index count=
 W(Z.of_nat(keyCode(ScanFastKey.keyAt(frontInput m)(Z.to_nat(U index))(Z.to_nat(U count))))).
Proof.
 intros Groups Interval Size;subst groups;unfold keyAtValue;rewrite dispatch_source.
 rewrite(key_first_inside m index count Interval Size).
 rewrite (key_oracle_local (keyRead m index)
   (fun k=>ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)+1+1+k))
   (ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)+1))(Z.to_nat(U count))).
 - rewrite source;reflexivity.
 - intros k Reached;apply(key_read_inside m index count k Interval Size Reached).
Qed.
Print Assumptions key_at_source.
End AguaLFrontSourceKeyInput.
