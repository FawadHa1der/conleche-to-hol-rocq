(** Exact finite copying between declaration records and the allocated
    preparation buffer, with cell readback and untouched-array lifetime. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLBceState AguaLHoistZeroMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLBceState AguaLHoistZeroMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepRecordMemory.
Fixpoint recordCopyMemory n m destination source base origin index:=match n with
 |O=>m
 |Datatypes.S rest=>recordCopyMemory rest
   (set64 m destination(add base index)(readWord m source(add origin index)))destination source base origin(add index(W 1))
 end.
Local Opaque U W add set64 readWord.
Theorem other_array n m destination source base origin index a:a<>destination->
 words(recordCopyMemory n m destination source base origin index)a=words m a.
Proof.
 revert m index;induction n as[|n IH];intros m index Different;[reflexivity|].
 cbn[recordCopyMemory];rewrite IH by exact Different;apply words_set64_other;congruence.
Qed.
Theorem sizes n m destination source base origin index a:
 List.length(words(recordCopyMemory n m destination source base origin index)a)=List.length(words m a).
Proof. revert m index;induction n;intros;[reflexivity|cbn[recordCopyMemory];rewrite IHn;apply size_set64]. Qed.
Theorem bytes_frame n m destination source base origin index a:
 bytes(recordCopyMemory n m destination source base origin index)a=bytes m a.
Proof. revert m index;induction n;intros;[reflexivity|cbn[recordCopyMemory];rewrite IHn;reflexivity]. Qed.
Theorem outside n m destination source base origin index address:
 U base+U index+Z.of_nat n<wordModulus->
 (U address<U base+U index\/U base+U index+Z.of_nat n<=U address)->
 readWord(recordCopyMemory n m destination source base origin index)destination address=readWord m destination address.
Proof.
 revert m index address;induction n as[|n IH];intros m index address Small Outside;[reflexivity|].
 cbn[recordCopyMemory];pose proof(hoist_zero_next base index n Small)as Next.
 rewrite(IH _ (add index(W 1))address).
 - apply read_word_set64_index;intro Same;apply(f_equal U)in Same;rewrite(hoist_zero_address base index(Datatypes.S n)Small)in Same.
   rewrite Nat2Z.inj_succ in Outside;destruct Outside;lia.
 - rewrite Next,Nat2Z.inj_succ in *;lia.
 - rewrite Next,Nat2Z.inj_succ in *;destruct Outside;[left|right];lia.
Qed.
Theorem written n m destination source base origin index offset:
 source<>destination->U base+U index+Z.of_nat n<wordModulus->
 U base+U index+Z.of_nat n<=Z.of_nat(List.length(words m destination))->0<=offset<Z.of_nat n->
 readWord(recordCopyMemory n m destination source base origin index)destination(W(U base+U index+offset))=
 readWord m source(W(U origin+U index+offset)).
Proof.
 revert m index offset;induction n as[|n IH];intros m index offset Different Small Room Inside;[cbn in Inside;lia|].
 pose proof(hoist_zero_next base index n Small)as Next.
 pose proof(hoist_zero_address base index(Datatypes.S n)Small)as Address.
 cbn[recordCopyMemory];destruct(Z.eq_dec offset 0)as[->|Positive].
 - rewrite(outside n _ destination source base origin(add index(W 1))(W(U base+U index+0))).
   + replace(W(U base+U index+0))with(add base index)by(apply U_injective;rewrite add_unsigned,U_W;f_equal;lia).
     rewrite read_word_here.
     * replace(W(U origin+U index+0))with(add origin index)by(apply U_injective;rewrite add_unsigned,U_W;f_equal;lia);reflexivity.
     * unfold bound;apply Z.ltb_lt;rewrite Address;rewrite Nat2Z.inj_succ in Room;lia.
   + rewrite Next;rewrite Nat2Z.inj_succ in Small;lia.
   + left;rewrite U_W,Z.mod_small;[rewrite Next;lia|pose proof(U_range base);pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia].
 - replace(W(U base+U index+offset))with(W(U base+U(add index(W 1))+(offset-1)))by(rewrite Next;f_equal;lia).
   rewrite IH.
   + replace(W(U origin+U(add index(W 1))+(offset-1)))with(W(U origin+U index+offset))by(rewrite Next;f_equal;lia).
     apply read_word_set64_other;congruence.
   + exact Different.
   + rewrite Next;rewrite Nat2Z.inj_succ in Small;lia.
   + rewrite Next,size_set64;rewrite Nat2Z.inj_succ in Room;lia.
   + rewrite Nat2Z.inj_succ in Inside;lia.
Qed.
End AguaLPrepRecordMemory.
Print Assumptions AguaLPrepRecordMemory.written.
