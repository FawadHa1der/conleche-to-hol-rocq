(** The suffix traversal cannot emit more entries than it has inspected.
    In particular its output counter cannot wrap within the accepted total. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistZeroMemory AguaLPrepRest.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistZeroMemory AguaLPrepRest.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepRestBounds.
Local Opaque U W add set64 readWord.
Lemma prep_rest_increment value:U value+1<wordModulus->U(add value(W 1))=U value+1.
Proof.
 intro Small;rewrite add_unsigned;change((U value+1)mod wordModulus=U value+1).
 apply Z.mod_small;pose proof(U_range value);lia.
Qed.
Theorem prep_rest_bounds n m out used next index:
 U index+Z.of_nat n<wordModulus->U next<=U index->
 U next<=U(fst(prepRestResult n m out used next index))<=U index+Z.of_nat n.
Proof.
 revert m out used next index;induction n as[|n IH];intros m out used next index Small Order.
 - cbn[prepRestResult fst];lia.
 - rewrite Nat2Z.inj_succ in Small;cbn[prepRestResult].
   assert(IndexNext:U(add index(W 1))=U index+1)by(apply prep_rest_increment;lia).
   destruct(U(readWord m(tier0 200)(add used index))=?0).
   + assert(OutNext:U(add next(W 1))=U next+1)by(apply prep_rest_increment;lia).
     pose proof(IH(set64 m(tier0 200)(add out next)index)out used(add next(W 1))(add index(W 1))
       ltac:(rewrite IndexNext;lia)ltac:(rewrite OutNext,IndexNext;lia))as Bound.
     rewrite OutNext,IndexNext in Bound;rewrite Nat2Z.inj_succ;lia.
   + pose proof(IH m out used next(add index(W 1))ltac:(rewrite IndexNext;lia)ltac:(rewrite IndexNext;lia))as Bound.
     rewrite IndexNext in Bound;rewrite Nat2Z.inj_succ;lia.
Qed.
End AguaLPrepRestBounds.
Print Assumptions AguaLPrepRestBounds.prep_rest_bounds.
