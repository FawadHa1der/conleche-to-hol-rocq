(** Readback and lifetime for the exact finite hoist-zero write sequence.
    Geometry is supplied by the preceding actual workspace allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState AguaLHoistZero.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState AguaLHoistZero.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistZeroMemory.
Local Opaque U W add set64 readWord.
Lemma hoist_zero_next base index n:
 U base+U index+Z.of_nat(Datatypes.S n)<wordModulus->U(add index(W 1))=U index+1.
Proof.
 intro Small;rewrite add_unsigned;change((U index+1)mod wordModulus=U index+1).
 apply Z.mod_small;pose proof(U_range base);pose proof(U_range index);lia.
Qed.
Lemma hoist_zero_address base index n:
 U base+U index+Z.of_nat n<wordModulus->U(add base index)=U base+U index.
Proof.
 intro Small;rewrite add_unsigned;apply Z.mod_small;pose proof(U_range base);pose proof(U_range index);lia.
Qed.
Theorem hoist_zero_memory_outside n m base index address:
 U base+U index+Z.of_nat n<wordModulus->
 (U address<U base+U index\/U base+U index+Z.of_nat n<=U address)->
 readWord(hoistZeroMemory m base index n)(tier0 200)address=readWord m(tier0 200)address.
Proof.
 revert m base index address;induction n as[|n IH];intros m base index address Small Outside;[reflexivity|].
 cbn[hoistZeroMemory].
 pose proof(hoist_zero_next base index n Small)as Next.
 rewrite(IH _ base(add index(W 1))address).
 - apply read_word_set64_index;intro Same;apply(f_equal U)in Same;rewrite(hoist_zero_address base index(Datatypes.S n)Small)in Same.
   rewrite Nat2Z.inj_succ in Outside;destruct Outside;lia.
 - rewrite Next,Nat2Z.inj_succ in *;lia.
 - rewrite Next,Nat2Z.inj_succ in *;destruct Outside;[left|right];lia.
Qed.
Theorem hoist_zero_memory_written n m base index offset:
 U base+U index+Z.of_nat n<wordModulus->
 U base+U index+Z.of_nat n<=Z.of_nat(List.length(words m(tier0 200)))->
 0<=offset<Z.of_nat n->
 readWord(hoistZeroMemory m base index n)(tier0 200)(W(U base+U index+offset))=W 0.
Proof.
 revert m base index offset;induction n as[|n IH];intros m base index offset Small Room Inside;[cbn in Inside;lia|].
 pose proof(hoist_zero_next base index n Small)as Next.
 pose proof(hoist_zero_address base index(Datatypes.S n)Small)as Address.
 cbn[hoistZeroMemory];destruct(Z.eq_dec offset 0)as[->|Positive].
 - rewrite(hoist_zero_memory_outside n _ base(add index(W 1))(W(U base+U index+0))).
   + replace(W(U base+U index+0))with(add base index)by(apply U_injective;rewrite Address,U_W,Z.mod_small;[lia|pose proof(U_range base);pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia]).
     apply read_word_here;unfold bound;apply Z.ltb_lt;rewrite Address;rewrite Nat2Z.inj_succ in Room;lia.
   + rewrite Next;rewrite Nat2Z.inj_succ in Small;lia.
   + left;rewrite U_W,Z.mod_small;[rewrite Next;lia|pose proof(U_range base);pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia].
 - replace(W(U base+U index+offset))with(W(U base+U(add index(W 1))+(offset-1)))by(rewrite Next;f_equal;lia).
   apply IH.
   + rewrite Next;rewrite Nat2Z.inj_succ in Small;lia.
   + rewrite Next,size_set64;rewrite Nat2Z.inj_succ in Room;lia.
   + rewrite Nat2Z.inj_succ in Inside;lia.
Qed.
End AguaLHoistZeroMemory.
Print Assumptions AguaLHoistZeroMemory.hoist_zero_memory_written.
Print Assumptions AguaLHoistZeroMemory.hoist_zero_memory_outside.
