(** Actual list byte loads and word cursor guards determine the exact source
    byte and natural cursor; no decoded-input or cursor oracle is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursor.
Import ListNotations X64Words AguaL AguaLFrontInputList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveListCursor.
Local Opaque U W add UB B.
Theorem list_cursor_word cursor:W(Z.of_nat(Z.to_nat(U cursor)))=cursor.
Proof. rewrite Z2Nat.id by apply U_range;apply W_U. Qed.
Theorem list_cursor_byte m cursor b:getZ(bytes m 243)(U cursor)=Some b->
 Z.of_nat(ScanCursor.byteAt(frontInput m)(Z.to_nat(U cursor)))=UB b.
Proof.
 intro Byte;unfold ScanCursor.byteAt;rewrite front_input_nth,Z2Nat.id by apply U_range.
 unfold getD;rewrite Byte;reflexivity.
Qed.
Theorem list_cursor_byte_is m cursor b number:getZ(bytes m 243)(U cursor)=Some b->0<=number<256->
 (W(UB b)=W number<->ScanCursor.byteAt(frontInput m)(Z.to_nat(U cursor))=Z.to_nat number).
Proof.
 intros Byte Range;pose proof(list_cursor_byte m cursor b Byte)as Actual;split.
 - intro Equal;apply(f_equal U)in Equal;rewrite !U_W,!Z.mod_small in Equal by(pose proof(UB_range b);unfold wordModulus;lia).
   apply Nat2Z.inj;rewrite Z2Nat.id by lia;lia.
 - intro Equal;rewrite Equal,Z2Nat.id in Actual by lia;rewrite <-Actual;reflexivity.
Qed.
Theorem list_cursor_bound m cursor:
 Z.of_nat(List.length(bytes m 243))<wordModulus->U cursor<U(len8 m 243)->
 (Z.to_nat(U cursor)<List.length(frontInput m))%nat.
Proof.
 intros Size Bound;unfold len8 in Bound;rewrite U_W,Z.mod_small in Bound by lia.
 unfold frontInput;rewrite length_map;pose proof(U_range cursor);lia.
Qed.
Theorem list_cursor_next m cursor:U cursor<U(len8 m 243)->
 Z.to_nat(U(add cursor(W 1)))=Datatypes.S(Z.to_nat(U cursor)).
Proof.
 intro Bound;pose proof(U_range cursor);pose proof(U_range(len8 m 243)).
 rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by lia;lia.
Qed.
End AguaLFrontInductiveListCursor.
Print Assumptions AguaLFrontInductiveListCursor.list_cursor_byte_is.
