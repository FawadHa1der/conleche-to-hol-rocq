(** Source subtraction and the nineteen-digit clamp select an exact positive
    prefix of the remaining input, with no modular wrap in the cursor update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontNatDecModel.
Import ListNotations X64Words AguaLArenaHandleBitOps AguaLFrontNatDecModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecChunkSize.
Local Opaque U W add sub.
Theorem nat_dec_chunk_size cursor ending first remaining:
 U cursor=Z.of_nat first->U ending=Z.of_nat(first+remaining)->
 U(natDecChunkLength cursor ending)=Z.of_nat(Nat.min 19 remaining) /\
 U(add cursor(natDecChunkLength cursor ending))=Z.of_nat(first+Nat.min 19 remaining).
Proof.
 intros Cursor Ending;pose proof(U_range cursor)as C;pose proof(U_range ending)as E.
 assert(Remaining:U(sub ending cursor)=Z.of_nat remaining).
 { rewrite sub_unsigned,Z.mod_small;rewrite Cursor,Ending,Nat2Z.inj_add;lia. }
 assert(Size:U(natDecChunkLength cursor ending)=Z.of_nat(Nat.min 19 remaining)).
 { unfold natDecChunkLength;rewrite Remaining;change(U(W 19))with 19.
   destruct(19<?Z.of_nat remaining)eqn:Long.
   - apply Z.ltb_lt in Long;rewrite Nat.min_l by lia;reflexivity.
   - apply Z.ltb_ge in Long;rewrite Nat.min_r by lia;exact Remaining. }
 split;[exact Size|rewrite add_unsigned,Size,Cursor,Z.mod_small;[rewrite Nat2Z.inj_add;reflexivity|pose proof(Nat.le_min_r 19 remaining);rewrite Nat2Z.inj_add in Ending;lia]].
Qed.
End AguaLFrontNatDecChunkSize.
Print Assumptions AguaLFrontNatDecChunkSize.nat_dec_chunk_size.
