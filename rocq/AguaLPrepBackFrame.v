(** Copy-back preserves its staging buffer and all other arrays, and
    confines every declaration write to the emitted row interval. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepBack AguaLPrepCopyGeometry.
Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepBack AguaLPrepCopyGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepBackFrame.
Theorem back_record8 m buffer index:backRecord(W 8)m buffer index=recordCopyMemory 8 m(tier0 67)(tier0 200)
 (recordBase(W 1)index)(recordBase buffer index)(W 0).
Proof. unfold backRecord;rewrite(proj2(proj2 constants));reflexivity. Qed.
Local Opaque U W add mul set64 readWord recordCopyMemory backRecord.
Theorem arrays n m buffer index a:a<>tier0 67->
 words(prepBackMemory(W 8)n m buffer index)a=words m a.
Proof.
 revert m index;induction n as[|n IH];intros m index Different;[reflexivity|].
 cbn[prepBackMemory];rewrite IH by exact Different;rewrite back_record8;apply AguaLPrepRecordMemory.other_array;exact Different.
Qed.
Theorem sizes n m buffer index a:
 List.length(words(prepBackMemory(W 8)n m buffer index)a)=List.length(words m a).
Proof. revert m index;induction n;intros;[reflexivity|cbn[prepBackMemory];rewrite IHn,back_record8;apply AguaLPrepRecordMemory.sizes]. Qed.
Theorem bytes_frame n m buffer index a:bytes(prepBackMemory(W 8)n m buffer index)a=bytes m a.
Proof. revert m index;induction n;intros;[reflexivity|cbn[prepBackMemory];rewrite IHn,back_record8;apply AguaLPrepRecordMemory.bytes_frame]. Qed.
Theorem outside n m buffer index address:
 1+8*(U index+Z.of_nat n)<wordModulus->
 (U address<1+8*U index\/1+8*(U index+Z.of_nat n)<=U address)->
 readWord(prepBackMemory(W 8)n m buffer index)(tier0 67)address=readWord m(tier0 67)address.
Proof.
 revert m index address;induction n as[|n IH];intros m index address Small Outside;[reflexivity|].
 assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia).
 assert(Base:U(recordBase(W 1)index)=1+8*U index).
 { rewrite(record_base_unsigned(W 1)index index ltac:(lia));rewrite(proj1(proj2 constants));[reflexivity|rewrite Nat2Z.inj_succ in Small;lia]. }
 cbn[prepBackMemory];rewrite(IH _ (add index(W 1))address).
 - rewrite back_record8;apply AguaLPrepRecordMemory.outside.
   + rewrite(proj1 constants),Base;change(1+8*U index+0+8<wordModulus);rewrite Nat2Z.inj_succ in Small;lia.
   + rewrite(proj1 constants),Base;change(U address<1+8*U index+0\/1+8*U index+0+8<=U address).
     rewrite Nat2Z.inj_succ in Outside;destruct Outside;[left|right];lia.
 - rewrite Next;rewrite Nat2Z.inj_succ in Small;lia.
 - rewrite Next;rewrite Nat2Z.inj_succ in Outside;destruct Outside;[left|right];lia.
Qed.
End AguaLPrepBackFrame.
Print Assumptions AguaLPrepBackFrame.outside.
