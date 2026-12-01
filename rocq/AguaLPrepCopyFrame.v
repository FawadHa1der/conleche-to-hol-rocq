(** Whole record-copy traversal lifetime: original declaration rows and
    selector cells survive all staging-buffer writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepCopy AguaLPrepCopyGeometry.
Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepCopy AguaLPrepCopyGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepCopyFrame.
Local Opaque U W add mul set64 readWord recordCopyMemory copyRecord.
Theorem arrays n m out buffer index a:a<>tier0 200->
 words(prepCopyMemory(W 8)n m out buffer index)a=words m a.
Proof.
 revert m index;induction n as[|n IH];intros m index Different;[reflexivity|].
 cbn[prepCopyMemory];rewrite IH by exact Different;rewrite copy_record8;apply AguaLPrepRecordMemory.other_array;exact Different.
Qed.
Theorem sizes n m out buffer index a:
 List.length(words(prepCopyMemory(W 8)n m out buffer index)a)=List.length(words m a).
Proof. revert m index;induction n;intros;[reflexivity|cbn[prepCopyMemory];rewrite IHn,copy_record8;apply AguaLPrepRecordMemory.sizes]. Qed.
Theorem bytes_frame n m out buffer index a:bytes(prepCopyMemory(W 8)n m out buffer index)a=bytes m a.
Proof. revert m index;induction n;intros;[reflexivity|cbn[prepCopyMemory];rewrite IHn,copy_record8;apply AguaLPrepRecordMemory.bytes_frame]. Qed.
Theorem outside n m out buffer index address:
 U buffer+8*(U index+Z.of_nat n)<wordModulus->
 (U address<U buffer+8*U index\/U buffer+8*(U index+Z.of_nat n)<=U address)->
 readWord(prepCopyMemory(W 8)n m out buffer index)(tier0 200)address=readWord m(tier0 200)address.
Proof.
 revert m index address;induction n as[|n IH];intros m index address Small Outside;[reflexivity|].
 assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range buffer);pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia).
 cbn[prepCopyMemory];rewrite(IH _ (add index(W 1))address).
 - rewrite copy_record8;apply AguaLPrepRecordMemory.outside.
   + rewrite(proj1 constants),(record_base_unsigned buffer index index ltac:(lia)ltac:(pose proof(U_range buffer);pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia)).
     change(U buffer+8*U index+0+8<wordModulus);rewrite Nat2Z.inj_succ in Small;lia.
   + rewrite(proj1 constants),(record_base_unsigned buffer index index ltac:(lia)ltac:(pose proof(U_range buffer);pose proof(U_range index);rewrite Nat2Z.inj_succ in Small;lia)).
     change(U address<U buffer+8*U index+0\/U buffer+8*U index+0+8<=U address).
     rewrite Nat2Z.inj_succ in Outside;destruct Outside;[left|right];lia.
 - rewrite Next;rewrite Nat2Z.inj_succ in Small;lia.
 - rewrite Next;rewrite Nat2Z.inj_succ in Outside;destruct Outside;[left|right];lia.
Qed.
Theorem selectors n m out buffer count index query:
 CopyWorkspace m out buffer count->U index+Z.of_nat n<=U count->U query<U count->
 readWord(prepCopyMemory(W 8)n m out buffer index)(tier0 200)(add out query)=readWord m(tier0 200)(add out query).
Proof.
 intros[Separate[Small Room]]End Query;apply outside;[lia|left].
 assert(Address:U(add out query)=U out+U query).
 { rewrite add_unsigned;apply Z.mod_small;pose proof(U_range out);pose proof(U_range query);pose proof(U_range buffer);pose proof(U_range count);lia. }
 rewrite Address;pose proof(U_range index);lia.
Qed.
End AguaLPrepCopyFrame.
Print Assumptions AguaLPrepCopyFrame.selectors.
