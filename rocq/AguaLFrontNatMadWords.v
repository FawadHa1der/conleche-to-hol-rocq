(** Exact multiword multiply/add arithmetic for the pool limb update. The
    final carry is retained explicitly and denotes the full unbounded result. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaExprPhysical AguaLFrontNatMadArithmetic.
Import ListNotations X64Words AguaLArenaExprPhysical AguaLFrontNatMadArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadWords.
Fixpoint limbValueZ(xs:list word):Z:=match xs with[]=>0|x::xs=>U x+wordModulus*limbValueZ xs end.
Fixpoint madWords(xs:list word)multiplier carry:list word*word:=match xs with
|[] =>([],carry)
|x::xs=>let '(rest,last):=madWords xs multiplier(madCarry x multiplier carry)in(madLow x multiplier carry::rest,last)
end.
Theorem limb_value_z xs:limbValueZ xs=Z.of_nat(exprLimbValue xs).
Proof.
 induction xs as[|x xs IH];[reflexivity|];cbn[limbValueZ exprLimbValue].
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,<-IH,!Z2Nat.id by(first[pose proof(U_range x);lia|reflexivity]);reflexivity.
Qed.
Theorem mad_words_length xs multiplier carry ys last:madWords xs multiplier carry=(ys,last)->List.length ys=List.length xs.
Proof.
 revert carry ys last;induction xs as[|x xs IH];intros carry ys last;cbn[madWords].
 - intro E;injection E as <- <-;reflexivity.
 - destruct(madWords xs multiplier(madCarry x multiplier carry))as[rest final]eqn:Rest.
   intro E;injection E as <- <-;cbn[List.length];f_equal;exact(IH _ _ _ Rest).
Qed.
Theorem mad_words_value xs multiplier carry ys last:madWords xs multiplier carry=(ys,last)->
 limbValueZ ys+wordModulus^(Z.of_nat(List.length xs))*U last=limbValueZ xs*U multiplier+U carry.
Proof.
 revert carry ys last;induction xs as[|x xs IH];intros carry ys last;cbn[madWords].
 - intro E;injection E as <- <-;cbn[limbValueZ List.length Z.of_nat Z.pow];ring.
 - destruct(madWords xs multiplier(madCarry x multiplier carry))as[rest final]eqn:Rest.
   intro E;injection E as <- <-;specialize(IH _ _ _ Rest).
   cbn[limbValueZ List.length];rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   pose proof(nat_mad_limb x multiplier carry);nia.
Qed.
End AguaLFrontNatMadWords.
Print Assumptions AguaLFrontNatMadWords.mad_words_value.
