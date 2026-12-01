(** Actual suffix-copy stores retain source arenas, byte inputs, all lengths,
    and every workspace cell outside the output portion they can write. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLBceState
 AguaLFrontLowArrayFrame AguaLHoistZeroMemory AguaLPrepRest AguaLPrepRestBounds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLBceState
 AguaLFrontLowArrayFrame AguaLHoistZeroMemory AguaLPrepRest AguaLPrepRestBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepRestFrame.
Local Opaque U W add set64 readWord.
Theorem prep_rest_low_arrays n m out used next index:
 LowArrayFrame m(snd(prepRestResult n m out used next index)).
Proof.
 revert m next index;induction n as[|n IH];intros m next index a Low;[reflexivity|].
 cbn[prepRestResult];destruct(U(readWord m(tier0 200)(add used index))=?0).
 - rewrite(IH _ _ _ a Low);apply words_set64_other;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia.
 - apply IH;exact Low.
Qed.
Theorem prep_rest_sizes n m out used next index a:
 List.length(words(snd(prepRestResult n m out used next index))a)=List.length(words m a).
Proof.
 revert m next index;induction n as[|n IH];intros m next index;[reflexivity|].
 cbn[prepRestResult];destruct(U(readWord m(tier0 200)(add used index))=?0);rewrite IH;[apply size_set64|reflexivity].
Qed.
Theorem prep_rest_bytes n m out used next index a:
 bytes(snd(prepRestResult n m out used next index))a=bytes m a.
Proof.
 revert m next index;induction n as[|n IH];intros m next index;[reflexivity|].
 cbn[prepRestResult];destruct(U(readWord m(tier0 200)(add used index))=?0);rewrite IH;reflexivity.
Qed.
Theorem prep_rest_outside n m out used next index address:
 U out+U index+Z.of_nat n<wordModulus->U next<=U index->
 (U address<U out+U next\/U out+U index+Z.of_nat n<=U address)->
 readWord(snd(prepRestResult n m out used next index))(tier0 200)address=readWord m(tier0 200)address.
Proof.
 revert m next index;induction n as[|n IH];intros m next index Small Order Outside;[reflexivity|].
 assert(IndexNext:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range out);rewrite Nat2Z.inj_succ in Small;lia).
 cbn[prepRestResult];destruct(U(readWord m(tier0 200)(add used index))=?0).
 - assert(OutNext:U(add next(W 1))=U next+1)by(apply prep_rest_increment;pose proof(U_range out);rewrite Nat2Z.inj_succ in Small;lia).
   rewrite(IH _ _ _).
   + apply read_word_set64_index;intro Same;apply(f_equal U)in Same.
     rewrite(hoist_zero_address out next(Datatypes.S n)ltac:(lia))in Same.
     destruct Outside;pose proof(U_range index);rewrite Nat2Z.inj_succ in *;lia.
   + rewrite IndexNext;rewrite Nat2Z.inj_succ in Small;lia.
   + rewrite OutNext,IndexNext;lia.
   + rewrite OutNext,IndexNext;rewrite Nat2Z.inj_succ in Outside;destruct Outside;[left|right];lia.
 - apply IH.
   + rewrite IndexNext;rewrite Nat2Z.inj_succ in Small;lia.
   + rewrite IndexNext;lia.
   + rewrite IndexNext;rewrite Nat2Z.inj_succ in Outside;destruct Outside;[left|right];lia.
Qed.
End AguaLPrepRestFrame.
Print Assumptions AguaLPrepRestFrame.prep_rest_outside.
