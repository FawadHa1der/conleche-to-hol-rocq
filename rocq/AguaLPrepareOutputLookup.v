(** Random access to the declaration meanings proved for the actual
    ordered preparation output vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLPrepareOutput AguaLPrepareOutputJoin AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLPrepareOutput AguaLPrepareOutputJoin AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareOutputLookup.
Theorem output_at output:forall m out index declarations position declaration,
 PreparationOutput m out index declarations output->nth_error output position=Some declaration->
 nth_error declarations(Z.to_nat(U(readWord m(tier0 200)(add out(advance index position)))))=Some declaration.
Proof.
 induction output as[|head output IH];intros m out index declarations position declaration Before Found.
 - destruct position;discriminate.
 - cbn[PreparationOutput]in Before;destruct Before as[Head Tail];destruct position as[|position].
   + cbn[nth_error]in Found;injection Found as Same;subst head;exact Head.
   + cbn[nth_error]in Found;exact(IH m out(add index(W 1))declarations position declaration Tail Found).
Qed.
Theorem zero_at m out declarations output count position declaration:
 U count=Z.of_nat(List.length output)->PreparationOutput m out(W 0)declarations output->
 nth_error output position=Some declaration->
 nth_error declarations(Z.to_nat(U(readWord m(tier0 200)(add out(W(Z.of_nat position))))))=Some declaration.
Proof.
 intros Count Output Found;pose proof(output_at output m out(W 0)declarations position declaration Output Found)as Read.
 assert(Inside:(position<List.length output)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(Index:U(W(Z.of_nat position))=Z.of_nat position)by(apply(preparation_index_unsigned count position);rewrite Count;lia).
 rewrite(advance_zero position(W(Z.of_nat position))Index)in Read;exact Read.
Qed.
End AguaLPrepareOutputLookup.
Print Assumptions AguaLPrepareOutputLookup.zero_at.
