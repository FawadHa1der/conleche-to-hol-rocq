(** Both SWAR branches perform only their guarded eight-byte reads. Their
    arithmetic is total for arbitrary byte contents and width words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
 AguaLFrontReadNatCode AguaLFrontReadNatPacked.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
 AguaLFrontReadNatCode AguaLFrontReadNatPacked.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatPackedComplete.
Local Opaque word byte U W add sub mul evalBin le64.
Lemma back_read_bound ending back size:
 8<=back<=U ending ->U ending<=size ->U(sub ending(W back))+8<=size.
Proof.
 intros Back Size;pose proof(U_range ending).
 rewrite sub_unsigned,word_constant_value by lia;rewrite Z.mod_small;lia.
Qed.
Theorem read_nat_one_complete p k s:
 8<=U(locals s 1%nat) ->U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p k readNatOne s=Ok(q,t).
Proof.
 intros Lower Upper;cbn[readNatOne decimalLoadExpr decimalMaskExpr decimalStage decimalFinish
 step evalE evalArgs bind ld8x8 src8 setLoc locals heap Nat.eqb].
 unfold ld8x8;cbn[src8 heap setLoc].
 change(evalBin BSub(locals s 1)(W 8))with(sub(locals s 1)(W 8)).
 assert(Read:(U(sub(locals s 1)(W 8))+8<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;apply back_read_bound;lia).
 rewrite Read;cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb];eauto.
Qed.
Theorem read_nat_two_complete p k s:
 16<=U(locals s 1%nat) ->U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p k readNatTwo s=Ok(q,t).
Proof.
 intros Lower Upper;cbn[readNatTwo decimalLoadExpr decimalMaskExpr decimalStage decimalFinish
 step evalE evalArgs bind ld8x8 src8 setLoc locals heap Nat.eqb].
 unfold ld8x8;cbn[src8 heap setLoc].
 change(evalBin BSub(locals s 1)(W 16))with(sub(locals s 1)(W 16)).
 assert(First:(U(sub(locals s 1)(W 16))+8<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;apply back_read_bound;lia).
 rewrite First;cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb].
 change(evalBin BSub(locals s 1)(W 8))with(sub(locals s 1)(W 8)).
 assert(Last:(U(sub(locals s 1)(W 8))+8<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;apply back_read_bound;lia).
 rewrite Last;cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb];eauto.
Qed.
End AguaLFrontReadNatPackedComplete.
Print Assumptions AguaLFrontReadNatPackedComplete.read_nat_one_complete.
Print Assumptions AguaLFrontReadNatPackedComplete.read_nat_two_complete.
