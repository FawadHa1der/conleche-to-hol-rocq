(** The literal forty-bit allocation guard derives all arithmetic bounds for
    temporary level offsets and the disjoint high-handle encoding. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps.
Import X64Words X64CompilerBin AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelGeometry.
Local Opaque U W add sub evalBin.
Theorem temporary_offset_bound top:evalBin BShr top(W 40)=W 0->U top<1099511627776.
Proof.
 intro Guard;pose proof(word_shift_value top 40 ltac:(lia))as Shift;rewrite Guard in Shift;change(U(W 0))with 0 in Shift.
 change(0=U top/1099511627776)in Shift.
 pose proof(Z.div_mod(U top)1099511627776 ltac:(lia))as Division.
 pose proof(Z.mod_pos_bound(U top)1099511627776 ltac:(lia))as Remainder;lia.
Qed.
Theorem temporary_offset_add top n:U top<1099511627776->0<=n<=4294967296->U(add top(W n))=U top+n.
Proof.
 intros Top N;rewrite add_unsigned,(word_constant_value n)by(unfold wordModulus;lia).
 apply Z.mod_small;pose proof(U_range top);unfold wordModulus;lia.
Qed.
Theorem temporary_handle_decode top:U top<1099511627776->sub(add top(W 4294967296))(W 4294967296)=top.
Proof.
 intro Top;apply U_injective;rewrite sub_unsigned,(temporary_offset_add top 4294967296 Top ltac:(lia)).
 change(U(W 4294967296))with 4294967296;replace(U top+4294967296-4294967296)with(U top)by lia;apply Z.mod_small,U_range.
Qed.
Theorem temporary_handle_high top:U top<1099511627776->evalBin BShr(add top(W 4294967296))(W 32)<>W 0.
Proof.
 intros Top Zero;pose proof(word_shift_value(add top(W 4294967296))32 ltac:(lia))as Shift.
 rewrite Zero,(temporary_offset_add top 4294967296 Top ltac:(lia))in Shift;change(U(W 0))with 0 in Shift.
 change(0=(U top+4294967296)/4294967296)in Shift.
 pose proof(Z.div_mod(U top+4294967296)4294967296 ltac:(lia))as Division.
 pose proof(Z.mod_pos_bound(U top+4294967296)4294967296 ltac:(lia))as Remainder.
 pose proof(U_range top);lia.
Qed.
Theorem arena_handle_low handle:U handle<4294967296->evalBin BShr handle(W 32)=W 0.
Proof.
 intro Small;apply U_injective;rewrite(word_shift_value handle 32 ltac:(lia)).
 change(U(W 0))with 0;change(U handle/4294967296=0);apply Z.div_small;pose proof(U_range handle);lia.
Qed.
End AguaLTemporaryLevelGeometry.
Print Assumptions AguaLTemporaryLevelGeometry.temporary_handle_decode.
