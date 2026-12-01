(** Ordered output meanings depend only on the actual selector word array. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepareOutput.
Import X64Words AguaL AguaLArenaMemory AguaLPrepareOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareOutputArray.
Theorem frame output:forall m final out index declarations,
 words final(tier0 200)=words m(tier0 200)->PreparationOutput m out index declarations output->
 PreparationOutput final out index declarations output.
Proof.
 induction output as[|head rest IH];intros m final out index declarations Same Before;[exact I|].
 cbn[PreparationOutput]in Before|-*;destruct Before as[Head Tail];split.
 - unfold readWord;rewrite Same;exact Head.
 - exact(IH m final out(add index(W 1))declarations Same Tail).
Qed.
End AguaLPrepareOutputArray.
Print Assumptions AguaLPrepareOutputArray.frame.
